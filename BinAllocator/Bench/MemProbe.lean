/-
内存探针：把主循环拆成若干独立因子，逐一定位 RSS 随事件数增长的来源。
mode 0: 纯 Nat 递减循环（验证尾调用与运行时基线）
mode 1: 定长 Array 的 set!/pop/push 抖动
mode 2: 有界 TreeSet 的 insert/erase 抖动
mode 3: 完整 State.step 分配/回收循环
-/
import BinAllocator.Basic
import BinAllocator.Tests

open BinAllocator

-- mode 0：什么容器都不碰
def loopNat : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => loopNat k (acc + 1)

-- mode 1：64 元素数组反复 set!/pop/push
def loopArray : Nat → Array Nat → Array Nat
  | 0, a => a
  | k + 1, a =>
    let i := k % 64
    let a := a.set! i (a[i]! + 1)
    let a := if k % 3 = 0 then a.pop.push i else a
    loopArray k a

-- mode 2：有界 TreeSet，窗口 64 个订单号滚动插入/删除
def loopTree : Nat → Std.TreeSet Nat → Std.TreeSet Nat
  | 0, t => t
  | k + 1, t =>
    let ins := 100 + (k % 64)
    let del := 100 + ((k + 1) % 64)
    loopTree k (Std.TreeSet.erase (t.insert ins) del)

-- mode 3：真实状态机，滚动订单分配后立刻释放
def loopState : Nat → State → State
  | 0, s => s
  | k + 1, s =>
    let order := 100 + (k % 40)
    let (s1, v) := s.step (.alloc order)
    match v with
    | .allocated bin gen =>
      let (s2, _) := s1.step (.release bin order gen)
      loopState k s2
    | _ => loopState k s1

-- mode 4：1:1 复刻 bench 的 runStream 事件模式（pending 旧释放 + 周期越界事件）
structure PGen where
  nextOrder : Nat := 100
  tick : Nat := 0
  pending : List (BinId × OrderId × BinAllocator.Gen) := []

def loopBench : Nat → State → PGen → State
  | 0, s, _ => s
  | k + 1, s, g =>
    match g.pending with
    | p :: ps =>
      let e : Event := .release p.1 p.2.1 p.2.2
      let (s', _) := s.step e
      loopBench k s' { g with pending := ps }
    | [] =>
      if g.tick % 7 = 6 then
        let e : Event := .release 69 g.nextOrder 1
        let (s', _) := s.step e
        loopBench k s' { g with tick := g.tick + 1 }
      else
        let order := 100 + (g.tick % 40)
        let (s', v) := s.step (.alloc order)
        match v with
        | .allocated bin gen =>
          let g' : PGen :=
            { tick := g.tick + 1, nextOrder := g.nextOrder + 1,
              pending := [(bin, order, gen)] }
          loopBench k s' g'
        | _ => loopBench k s' { g with tick := g.tick + 1 }

-- mode 5：与 mode 4 完全相同的纯循环，仅由 IO main 调用（检验 IO 包装是否致泄漏）
-- mode 6：直接写成 IO 递归循环（检验 IO 递归的栈/闭包保留行为）
partial def loopBenchIO : Nat → State → PGen → IO State
  | 0, s, _ => pure s
  | k + 1, s, g =>
    match g.pending with
    | p :: ps =>
      let (s', _) := s.step (.release p.1 p.2.1 p.2.2)
      loopBenchIO k s' { g with pending := ps }
    | [] =>
      if g.tick % 7 = 6 then
        let (s', _) := s.step (.release 69 g.nextOrder 1)
        loopBenchIO k s' { g with tick := g.tick + 1 }
      else
        let order := 100 + (g.tick % 40)
        let (s', v) := s.step (.alloc order)
        match v with
        | .allocated bin gen =>
          let g' : PGen :=
            { tick := g.tick + 1, nextOrder := g.nextOrder + 1,
              pending := [(bin, order, gen)] }
          loopBenchIO k s' g'
        | _ => loopBenchIO k s' { g with tick := g.tick + 1 }

structure MTally where
  allocated : Nat := 0
  released : Nat := 0
  rejected : Nat := 0

def MTally.add (t : MTally) (v : Verdict) : MTally :=
  match v with
  | .allocated _ _ => { t with allocated := t.allocated + 1 }
  | .released _    => { t with released := t.released + 1 }
  | .rejected _    => { t with rejected := t.rejected + 1 }

-- mode 7：携带每步更新的 Tally 并返回 State × Tally（1:1 对齐 bench.runStream）
def loopTally (nbin : Nat) : Nat → State → PGen → MTally → State × MTally
  | 0, s, _, t => (s, t)
  | k + 1, s, g, t =>
    match g.pending with
    | p :: ps =>
      let e : Event := .release p.1 p.2.1 p.2.2
      let (s', v) := s.step e
      loopTally nbin k s' { g with pending := ps } (t.add v)
    | [] =>
      if g.tick % 7 = 6 then
        let e : Event := .release (nbin + 5) g.nextOrder 1
        let (s', v) := s.step e
        loopTally nbin k s' { g with tick := g.tick + 1 } (t.add v)
      else
        let order := 100 + (g.tick % 40)
        let (s', v) := s.step (.alloc order)
        match v with
        | .allocated bin gen =>
          let g' : PGen :=
            { tick := g.tick + 1, nextOrder := g.nextOrder + 1,
              pending := [(bin, order, gen)] }
          loopTally nbin k s' g' (t.add v)
        | _ => loopTally nbin k s' { g with tick := g.tick + 1 } (t.add v)

def main : List String → IO UInt32 := fun args => do
  let mode : Nat := args[0]?.bind String.toNat? |>.getD 0
  let n : Nat := args[1]?.bind String.toNat? |>.getD 1000000
  match mode with
  | 0 =>
    let r := loopNat n 0
    IO.println s!"mode0 loopNat       done, result={r}"
  | 1 =>
    let a := loopArray n (Array.replicate 64 0)
    IO.println s!"mode1 loopArray     done, size={a.size}"
  | 2 =>
    let t := loopTree n (∅ : Std.TreeSet Nat)
    IO.println s!"mode2 loopTree      done, size={t.size}"
  | 3 =>
    let s := loopState n (State.init 64 256)
    IO.println s!"mode3 loopState     done, processed={s.processed} free={s.freeCount}"
  | 4 =>
    let s := loopBench n (State.init 64 256) {}
    IO.println s!"mode4 loopBench     done, processed={s.processed} rejected={s.rejected} free={s.freeCount}"
  | 5 =>
    -- 纯循环在 IO main 中一次性求值
    let s := loopBench n (State.init 64 256) {}
    IO.println s!"mode5 pure-via-IO   done, processed={s.processed} rejected={s.rejected} free={s.freeCount}"
  | 6 =>
    let s ← loopBenchIO n (State.init 64 256) {}
    IO.println s!"mode6 IO-recursive  done, processed={s.processed} rejected={s.rejected} free={s.freeCount}"
  | 7 =>
    let (s, t) := loopTally 64 n (State.init 64 256) {} {}
    IO.println s!"mode7 loopTally     done, processed={s.processed} tally={t.rejected} free={s.freeCount}"
  | _ =>
    -- mode 8：先跑单元测试（与 bench 启动序列一致），再执行 tally 循环
    Tests.runAll
    let (s, t) := loopTally 64 n (State.init 64 256) {} {}
    IO.println s!"mode8 tests+tally   done, processed={s.processed} tally={t.rejected} free={s.freeCount}"
  return 0
