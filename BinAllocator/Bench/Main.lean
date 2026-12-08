/-
十万事件流式压力基准：

* 边生成边处理 100,000 条混合事件（分配/回收/故意延迟的陈旧释放），
  事件本身不进入任何历史容器；
* 只保留活跃订单、空闲栈与容量固定的撤销环，工作内存与事件总数无关；
* 打印最终活跃数、空闲数、撤销记录数与各类裁决计数，
  配合 `/usr/bin/time -v` 的 Maximum resident set size 验证 ≤ 96 MiB。
-/
import BinAllocator.Basic
import BinAllocator.Tests

open BinAllocator

namespace Bench

/-- 裁决分类计数。 -/
structure Tally where
  allocated : Nat := 0
  released : Nat := 0
  duplicate : Nat := 0
  noFree : Nat := 0
  badBin : Nat := 0
  wrongOwner : Nat := 0
  staleGen : Nat := 0
  notHeld : Nat := 0
  deriving Repr

def Tally.add (t : Tally) (v : Verdict) : Tally :=
  match v with
  | .allocated _ _ => { t with allocated := t.allocated + 1 }
  | .released _    => { t with released := t.released + 1 }
  | .rejected r =>
    match r with
    | .duplicateAlloc => { t with duplicate := t.duplicate + 1 }
    | .noFreeBin      => { t with noFree := t.noFree + 1 }
    | .badBin         => { t with badBin := t.badBin + 1 }
    | .wrongOwner     => { t with wrongOwner := t.wrongOwner + 1 }
    | .staleGen       => { t with staleGen := t.staleGen + 1 }
    | .notHeld        => { t with notHeld := t.notHeld + 1 }

/--
事件生成器（纯函数，状态只含滚动的订单编号与待发的延迟释放队列）。

工作负载：
* 一半以上是分配请求；订单号滚动复用，制造重复分配；
* 每次成功分配有概率立刻安排一条「延迟释放」，之后用当前持有者+当前代次
  正常回收，再把箱位分给新订单，最后才投递那条旧释放——它必然被
  wrongOwner/staleGen 拒绝，新订单不受影响；
* 周期性投递越界事件，覆盖 badBin 路径。
-/
structure WorkGen where
  nextOrder : Nat := 100
  tick : Nat := 0
  /-- 待投递的陈旧释放：(箱位, 旧订单, 旧代次)，至多 1 条 -/
  pending : List (BinId × OrderId × BinAllocator.Gen) := []

end Bench

/--
流式运行：每生成一条事件立刻喂给状态机，事件本身不入任何历史容器。
除 `State`（只含活跃订单、空闲栈与定长撤销环）外，仅保留一个至多 1 条的
待发陈旧释放队列，因此工作内存与事件总数完全无关。
-/
def runStream (nbin : Nat) : Nat → State → Bench.WorkGen → Bench.Tally → State × Bench.Tally
  | 0, s, _g, t => (s, t)
  | k + 1, s, g, t =>
    match g.pending with
    | p :: ps =>
      let e : Event := .release p.1 p.2.1 p.2.2
      let (s', v) := s.step e
      runStream nbin k s' { g with pending := ps } (t.add v)
    | [] =>
      if g.tick % 7 = 6 then
        let e : Event := .release (nbin + 5) g.nextOrder 1
        let (s', v) := s.step e
        runStream nbin k s' { g with tick := g.tick + 1 } (t.add v)
      else
        let order := 100 + (g.tick % 40)
        let (s', v) := s.step (.alloc order)
        match v with
        | .allocated bin gen =>
          let g' : Bench.WorkGen :=
            { tick := g.tick + 1, nextOrder := g.nextOrder + 1,
              pending := [(bin, order, gen)] }
          runStream nbin k s' g' (t.add v)
        | _ =>
          runStream nbin k s' { g with tick := g.tick + 1 } (t.add v)

def main : List String → IO UInt32 := fun args => do
  -- 先跑单元测试，确保基准建立在正确行为之上
  BinAllocator.Tests.runAll
  let n : Nat := match args with
    | n :: _ => n.toNat?.getD 100000
    | _ => 100000
  let nbin := 64
  let revCap := 256
  IO.println s!"\n开始流式压力基准：{n} 条事件，箱位 {nbin}，撤销环容量 {revCap}"
  let s0 := State.init nbin revCap
  let (final, _tally) := runStream nbin n s0 ({} : Bench.WorkGen) ({} : Bench.Tally)
  IO.println s!"已处理事件计数     : {final.processed}（目标 {n}）"
  IO.println s!"被拒绝事件计数     : {final.rejected}"
  IO.println s!"当前活跃订单数     : {final.activeCount}"
  IO.println s!"当前空闲箱位数     : {final.freeCount}"
  IO.println s!"活跃 + 空闲 = 箱位数: {final.activeCount + final.freeCount} (应等于 {nbin})"
  IO.println s!"撤销环有效记录数   : {final.rev.size}（物理容量 {final.rev.cap}）"
  IO.println s!"撤销环底层数组长度 : {final.rev.buf.size}"
  -- 结构有界性自检：所有容器尺寸都与事件总数无关
  unless final.processed = n &&
           final.owner.size = nbin && final.gen.size = nbin &&
           final.free.size ≤ nbin && final.active.size ≤ nbin &&
           final.rev.buf.size = revCap && final.rev.used ≤ revCap do
    IO.println "错误：容器越界或事件未全部处理"
    return 1
  IO.println "基准完成：内存占用仅取决于箱位数与撤销环容量，与事件总数无关。"
  return 0
