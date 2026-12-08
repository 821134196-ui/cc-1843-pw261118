/-
箱位分配 / 回收 / 事件检查器（无外部依赖，仅用核心 Std）。

设计要点：
* 箱位总数 `nbin` 在构造时固定；每个箱位带一个单调递增的「代次」`gen`。
* 每次成功分配都占用一个空闲箱位并把该箱位的代次 +1，释放事件必须同时
  匹配「当前持有者」与「当前代次」才有效。这样旧释放消息晚到时，箱位
  可能已经分配给新订单，旧消息会被识别为陈旧事件而拒绝，绝不会把新
  订单的箱位释放掉。
* 状态只保留活跃订单集合、空闲箱位栈和容量有界的撤销记录环形缓冲，
  不保存任何历史事件列表，因此内存与事件总数无关。
-/
import Std

namespace BinAllocator

/-- 箱位编号 -/
abbrev BinId := Nat
/-- 订单编号 -/
abbrev OrderId := Nat
/-- 箱位代次（fencing token）：每次重新分配递增 -/
abbrev Gen := Nat

/-- 输入事件。 -/
inductive Event where
  /-- 为订单 order 请求一个箱位 -/
  | alloc (order : OrderId)
  /-- 释放箱位 bin；必须带上分配时拿到的 order 与 gen，否则视为陈旧消息 -/
  | release (bin : BinId) (order : OrderId) (gen : Gen)
  deriving Repr, BEq

/-- 事件被拒绝的原因（检查器可见）。 -/
inductive RejectReason where
  /-- 重复分配：该订单仍持有箱位 -/
  | duplicateAlloc
  /-- 没有空闲箱位 -/
  | noFreeBin
  /-- 箱位编号越界 -/
  | badBin
  /-- 释放的订单与当前持有者不符（旧订单的迟到释放，箱位已给新订单） -/
  | wrongOwner
  /-- 代次不符（同一箱位的更老一代的释放消息晚到） -/
  | staleGen
  /-- 箱位本来就是空的 -/
  | notHeld
  deriving Repr, BEq, Inhabited

/-- 检查器对单条事件的裁决。 -/
inductive Verdict where
  /-- 分配成功，得到箱位与代次 -/
  | allocated (bin : BinId) (gen : Gen)
  /-- 释放成功，箱位回到空闲池 -/
  | released (bin : BinId)
  /-- 拒绝，并记录原因 -/
  | rejected (reason : RejectReason)
  deriving Repr, BEq

/--
容量有界的撤销记录环形缓冲。
`buf.size = cap`，有效元素为从 `head` 起的 `used` 个槽，逻辑上循环。
满了再写入会覆盖最老的一条，因此物理内存永远不超过 `cap` 条记录。
-/
structure RingBuffer (α : Type) where
  cap : Nat
  head : Nat
  used : Nat
  buf : Array α
  deriving Repr

namespace RingBuffer

/-- 容量为 cap 的空缓冲（cap = 0 时退化为永不记录）。 -/
def empty (cap : Nat) (dummy : α) : RingBuffer α :=
  ⟨cap, 0, 0, Array.replicate cap dummy⟩

/-- 当前缓冲中的有效记录条数（永远 ≤ cap）。 -/
def size (rb : RingBuffer α) : Nat := rb.used

/-- 缓冲是否已满。 -/
def isFull (rb : RingBuffer α) : Bool := rb.used = rb.cap

/-- 写入一条记录；缓冲满时覆盖最老记录，容量保持不变。 -/
def push (rb : RingBuffer α) (x : α) : RingBuffer α :=
  if rb.cap = 0 then
    rb
  else
    let slot := (rb.head + rb.used) % rb.cap
    let buf := rb.buf.set! slot x
    if rb.used = rb.cap then
      -- 满：覆盖 head 位置，整体旋转一格
      { rb with buf, head := (rb.head + 1) % rb.cap }
    else
      { rb with buf, used := rb.used + 1 }

/-- 按写入顺序（最老在前）导出有效记录。 -/
def toList [Inhabited α] (rb : RingBuffer α) : List α :=
  List.map (fun k => rb.buf[((rb.head + k) % rb.cap)]!)
    (List.range rb.used)

end RingBuffer

/-- 一条撤销记录：哪个事件为什么被拒绝。 -/
structure Revocation where
  order : OrderId
  reason : RejectReason
  deriving Repr, Inhabited

/--
箱位系统状态。

不变量（见 `BinAllocator.Proofs` 中的 `State.Valid`）：
1. `owner.size = nbin = gen.size`；
2. 空闲栈 `free` 恰好列出所有「无人持有」的箱位，且无重复；
3. 活跃订单集合 `active` 恰好是「持有箱位的订单」集合；
4. 每个活跃订单恰好持有一个箱位，每个被持有箱位恰好属于一个订单；
5. 撤销记录条数有界：`rev.used ≤ rev.cap`，且 `rev.buf.size = rev.cap`。
-/
structure State where
  nbin : Nat
  /-- owner[i] = some (o, g) 表示箱位 i 由订单 o 以代次 g 持有 -/
  owner : Array (Option (OrderId × Gen))
  /-- 每个箱位的当前代次（累计分配次数） -/
  gen : Array Gen
  /-- 空闲箱位栈（无重复；pop 取栈顶，push 回收入栈） -/
  free : Array BinId
  /-- 活跃（持有箱位的）订单集合 -/
  active : Std.TreeSet OrderId
  /-- 有界撤销记录 -/
  rev : RingBuffer Revocation
  /-- 已处理事件计数 -/
  processed : Nat
  /-- 被拒绝事件计数（单调不减） -/
  rejected : Nat
  deriving Repr

namespace State

/-- 容量为 nbin、撤销缓冲容量为 revCap 的初始状态。 -/
def init (nbin : Nat) (revCap : Nat) : State :=
  ⟨nbin,
   Array.replicate nbin none,
   Array.replicate nbin 0,
   Array.range nbin,
   ∅,
   RingBuffer.empty revCap ⟨0, .notHeld⟩,
   0, 0⟩

/-- 检查器：订单 order 当前是否仍持有箱位。 -/
def isActive (s : State) (order : OrderId) : Bool :=
  s.active.contains order

/-- 检查器：箱位 bin 当前是否空闲。 -/
def isFree (s : State) (bin : BinId) : Bool :=
  s.free.contains bin

/-- 检查器：查询箱位当前持有者与代次。 -/
def ownerOf (s : State) (bin : BinId) : Option (OrderId × Gen) :=
  if h : bin < s.owner.size then s.owner[bin] else none

/-- 检查器：查询订单当前持有的箱位（线性扫描，仅用于检查/测试）。 -/
def binOf (s : State) (order : OrderId) : Option BinId :=
  (Array.range s.nbin).find? fun bin =>
    (s.ownerOf bin).any fun p => p.1 == order

/-- 检查器：最近（至多 revCap 条）撤销记录，最老在前。 -/
def revocations (s : State) : List Revocation := s.rev.toList

/-- 检查器：当前空闲箱位数量。 -/
def freeCount (s : State) : Nat := s.free.size

/-- 检查器：当前活跃订单数量。 -/
def activeCount (s : State) : Nat := s.active.size

/-- 记录一次拒绝：只触碰撤销环与计数器。 -/
def markReject (s : State) (order : OrderId) (r : RejectReason) : State :=
  { s with rev := s.rev.push ⟨order, r⟩,
           processed := s.processed + 1,
           rejected := s.rejected + 1 }

/-- 改写指定箱位的登记（仅供内部与证明使用）。 -/
def setOwner (s : State) (bin : BinId) (v : Option (OrderId × Gen)) : State :=
  { s with owner := s.owner.set! bin v }

/--
处理一条事件，返回新状态与裁决。

分配：订单重复 → duplicateAlloc；无空闲箱位 → noFreeBin；
否则弹出空闲栈顶箱位，代次 +1 后交给该订单。

释放：编号越界 → badBin；空箱位 → notHeld；持有者不符 → wrongOwner
（旧订单的迟到释放，箱位已归新订单，新订单不受影响）；代次不符 →
staleGen；全部匹配才真正回收，箱位立即压回空闲栈，可立刻再分配。
-/
def step (s : State) (e : Event) : State × Verdict :=
  match e with
  | .alloc order =>
    if s.active.contains order then
      (s.markReject order .duplicateAlloc, .rejected .duplicateAlloc)
    else
      match s.free.back? with
      | none =>
        (s.markReject order .noFreeBin, .rejected .noFreeBin)
      | some bin =>
        let g := s.gen[bin]! + 1
        let s' : State :=
          { s with owner := s.owner.set! bin (some (order, g)),
                   gen := s.gen.set! bin g,
                   free := s.free.pop,
                   active := s.active.insert order,
                   processed := s.processed + 1 }
        (s', .allocated bin g)
  | .release bin order g =>
    match s.ownerOf bin with
    | none =>
      -- 编号越界或箱位本来空闲
      let r := if bin ≥ s.nbin then RejectReason.badBin else .notHeld
      (s.markReject order r, .rejected r)
    | some (cur, curGen) =>
      if cur != order then
        (s.markReject order .wrongOwner, .rejected .wrongOwner)
      else if curGen != g then
        (s.markReject order .staleGen, .rejected .staleGen)
      else
        let s' : State :=
          { s with owner := s.owner.set! bin none,
                   free := s.free.push bin,
                   active := s.active.erase order,
                   processed := s.processed + 1 }
        (s', .released bin)

/-- 逐条接受整段历史。 -/
def replay (s : State) (es : List Event) : State :=
  es.foldl (fun s e => (s.step e).1) s

/-- 检查器：裁决一条事件但不提交（只读预览）。 -/
def preview (s : State) (e : Event) : Verdict := (s.step e).2

end State
end BinAllocator
