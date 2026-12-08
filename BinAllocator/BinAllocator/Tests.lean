/-
可执行单元测试：覆盖分配/回收主路径、全部拒绝原因、迟到释放安全性、
环形缓冲覆盖语义，以及「整段重放 = 逐条接受」的具体实例。
-/
import BinAllocator.Basic

namespace BinAllocator
namespace Tests

/-- 简单断言：条件为假时打印失败信息并让进程以非零码退出。 -/
private def check (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"  [PASS] {name}"
  else
    IO.println s!"  [FAIL] {name}"
    throw (IO.userError s!"test failed: {name}")

/-- 1. 分配与回收主路径：回收的箱位立刻可以再分配。 -/
private def testAllocRelease : IO Unit := do
  IO.println "testAllocRelease"
  let s0 := State.init 2 4
  check "初始：两个箱位都空闲" (s0.freeCount = 2 && s0.activeCount = 0)
  let (s1, v1) := s0.step (.alloc 10)
  check "订单 10 分配成功" (match v1 with | .allocated _ _ => true | _ => false)
  let bin1 := match v1 with | .allocated b _ => b | _ => 0
  check "订单 10 处于活跃" (s1.isActive 10)
  check "占用后只剩一个空闲箱位" (s1.freeCount = 1)
  check "箱位归属可查" (s1.ownerOf bin1 == some (10, 1))
  -- 重复分配必须被拒绝
  let (s2, v2) := s1.step (.alloc 10)
  check "重复分配 → duplicateAlloc" (v2 == .rejected .duplicateAlloc)
  check "拒绝不改变活跃集合" (s2.activeCount = s1.activeCount)
  -- 第二个订单占满箱位
  let (s3, _) := s2.step (.alloc 20)
  let (s4, v4) := s3.step (.alloc 30)
  check "无空闲箱位 → noFreeBin" (v4 == .rejected .noFreeBin)
  -- 释放订单 10（必须携带正确代次 1）
  let (s5, v5) := s4.step (.release bin1 10 1)
  check "正确释放 → released" (match v5 with | .released _ => true | _ => false)
  check "释放后订单不再活跃" (!s5.isActive 10)
  check "箱位回到空闲池" (s5.isFree bin1)
  -- 关键需求：回收的箱位立刻可以交给新订单
  let (_, v6) := s5.step (.alloc 30)
  check "回收箱位立即再分配成功" (match v6 with | .allocated _ _ => true | _ => false)
  let bin6 := match v6 with | .allocated b _ => b | _ => 0
  check "新订单拿到的正是刚回收的箱位" (bin6 = bin1)
  let g6 := match v6 with | .allocated _ g => g | _ => 0
  check "重新分配时代次递增为 2" (g6 = 2)

/-- 2. 迟到释放安全：旧订单的陈旧释放绝不能赶走新订单。 -/
private def testStaleRelease : IO Unit := do
  IO.println "testStaleRelease"
  let s0 := State.init 1 8
  -- 订单 1 拿到唯一箱位，代次 1
  let (s1, v1) := s0.step (.alloc 1)
  let bin := match v1 with | .allocated b _ => b | _ => 99
  check "首次分配代次为 1" (v1 == .allocated bin 1)
  -- 订单 1 正常释放
  let (s2, v2) := s1.step (.release bin 1 1)
  check "订单 1 释放成功" (match v2 with | .released _ => true | _ => false)
  -- 箱位立即分配给订单 2，代次变为 2
  let (s3, v3) := s2.step (.alloc 2)
  check "订单 2 重新占用该箱位" (v3 == .allocated bin 2)
  check "订单 2 当前持有箱位" (s3.ownerOf bin == some (2, 2))
  -- 旧订单 1 的迟到释放（旧持有者 + 旧代次）
  let (s4, v4) := s3.step (.release bin 1 1)
  check "旧订单迟到释放 → wrongOwner" (v4 == .rejected .wrongOwner)
  check "新订单 2 依然持有箱位" (s4.ownerOf bin == some (2, 2))
  check "新订单 2 依然活跃" (s4.isActive 2)
  -- 同一订单携带更老代次的迟到释放 → staleGen
  let (s5, v5) := s4.step (.release bin 2 1)
  check "老代次释放 → staleGen" (v5 == .rejected .staleGen)
  check "staleGen 后新订单仍在" (s5.ownerOf bin == some (2, 2))
  -- 越界箱位 / 空箱位释放
  let (_, v6) := s5.step (.release 7 9 1)
  check "越界箱位 → badBin" (v6 == .rejected .badBin)
  let sEmpty := State.init 2 4
  let (_, v7) := sEmpty.step (.release 0 1 1)
  check "空闲箱位释放 → notHeld" (v7 == .rejected .notHeld)

/-- 3. 环形缓冲：写满后覆盖最老记录，物理条数永远有界。 -/
private def testRingBuffer : IO Unit := do
  IO.println "testRingBuffer"
  let cap := 3
  let rb0 := RingBuffer.empty cap (Revocation.mk 0 .notHeld)
  check "空缓冲 size = 0" (rb0.size = 0)
  let rb1 := rb0.push ⟨1, .wrongOwner⟩
  let rb2 := rb1.push ⟨2, .staleGen⟩
  let rb3 := rb2.push ⟨3, .badBin⟩
  check "写满后 size = cap" (rb3.size = cap)
  check "底层数组长度恒为 cap" (rb3.buf.size = cap)
  check "按写入顺序导出"
    (rb3.toList.length = 3 &&
     (rb3.toList.map Revocation.order) == [1, 2, 3] &&
     (rb3.toList.map Revocation.reason) ==
       [RejectReason.wrongOwner, RejectReason.staleGen, RejectReason.badBin])
  -- 再写两条：最老的 1、2 被覆盖
  let rb4 := rb3.push ⟨4, .noFreeBin⟩
  let rb5 := rb4.push ⟨5, .duplicateAlloc⟩
  check "覆盖后 size 仍为 cap" (rb5.size = cap)
  check "最老记录已被挤出"
    (rb5.toList.length = 3 &&
     (rb5.toList.map Revocation.order) == [3, 4, 5] &&
     (rb5.toList.map Revocation.reason) ==
       [RejectReason.badBin, RejectReason.noFreeBin, RejectReason.duplicateAlloc])
  -- cap = 0 时永不记录
  let rb00 := (RingBuffer.empty 0 (Revocation.mk 0 .notHeld)).push ⟨1, .badBin⟩
  check "cap = 0 的缓冲忽略写入" (rb00.size = 0 && rb00.buf.size = 0)

/-- 4. 整段历史重放与逐条 step 给出同一个状态。 -/
private def testReplayEquivalence : IO Unit := do
  IO.println "testReplayEquivalence"
  let events : List Event :=
    [ .alloc 1, .alloc 2, .alloc 1,                       -- 第三条是重复分配
      .release 0 1 1, .alloc 3,                          -- 回收后立即再分配
      .release 0 3 1,                                    -- 陈旧代次
      .release 9 1 1,                                    -- 越界
      .alloc 4, .release 1 2 1 ]                         -- 正常路径收尾
  let s0 := State.init 3 4
  -- 逐条接受
  let oneByOne := events.foldl (fun s e => (s.step e).1) s0
  -- 整段重放
  let replayed := s0.replay events
  let sameState (a b : State) : Bool :=
    a.nbin == b.nbin &&
    a.owner == b.owner &&
    a.gen == b.gen &&
    a.free == b.free &&
    a.processed == b.processed &&
    a.rejected == b.rejected
  check "重放结果 = 逐条接受结果" (sameState oneByOne replayed)
  -- 分段重放与合并重放一致
  let (es1, es2) := events.splitAt 4
  check "分段重放 = 合并重放"
    (sameState (State.replay (State.replay s0 es1) es2)
               (State.replay s0 (es1 ++ es2)))
  check "processed 计数等于事件总数" (replayed.processed = events.length)
  check "拒绝计数正确（重复/陈旧/越界共 3 条）" (replayed.rejected = 3)
  check "撤销环最多保留 cap 条" (replayed.rev.size ≤ 4)

/-- 5. 检查器只读视图与状态计数一致。 -/
private def testInspector : IO Unit := do
  IO.println "testInspector"
  let s0 := State.init 3 2
  let (s1, _) := s0.step (.alloc 7)
  check "isActive 与 activeCount 一致" (s1.isActive 7 && s1.activeCount = 1)
  check "binOf 能反查订单持有的箱位" ((s1.binOf 7).isSome)
  check "未知订单查不到箱位" ((s1.binOf 8).isNone)
  check "freeCount + activeCount = nbin"
    (s1.freeCount + s1.activeCount = s1.nbin)
  check "revocations 暴露最近拒绝记录"
    ((s1.step (.alloc 7)).1.revocations.length = 1)

def runAll : IO Unit := do
  IO.println "运行 BinAllocator 单元测试..."
  testAllocRelease
  testStaleRelease
  testRingBuffer
  testReplayEquivalence
  testInspector
  IO.println "全部测试通过。"

end Tests
end BinAllocator
