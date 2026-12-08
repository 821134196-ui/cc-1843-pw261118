/-
状态机正确性证明。

核心结论：
1. `init` 合法，且 `step` 的每一个分支都保持 `State.Valid`；
2. 同一箱位在任意事件前缀处理结束后，至多属于一个订单（`atMostOneOwner`）；
3. 迟到释放安全：箱位回收后立即重新分配给新订单，旧订单的迟到释放
   只会被拒绝，新订单的占用不受任何影响（`lateRelease_isRejected_and_preserves`）；
4. 稳定历史重放与逐条接受是同一个函数（`replay_eq_foldl_step`），因此结果
   天然一致；且重放保持不变量；
5. 资源有界：状态只含活跃订单、空闲栈和容量固定的撤销环（`bound`），
   与已处理事件总数无关。
-/
import BinAllocator.Basic

namespace BinAllocator

open Std

/-! ### 撤销环形缓冲的有界性 -/

namespace RingBuffer

/-- 写入后记录数不超过容量。 -/
theorem used_le_cap (rb : RingBuffer α) (x : α) (h : rb.used ≤ rb.cap) :
    (rb.push x).used ≤ rb.cap := by
  rw [push]
  split
  · exact h
  · split
    · exact h
    · have hne : rb.used ≠ rb.cap := ‹_›
      have hlt : rb.used < rb.cap := Nat.lt_of_le_of_ne h hne
      -- 此分支 used := rb.used + 1，而 used < cap
      show rb.used + 1 ≤ rb.cap
      exact Nat.succ_le_of_lt hlt

/-- 写入不改变容量与底层数组长度。 -/
theorem cap_push (rb : RingBuffer α) (x : α) :
    (rb.push x).cap = rb.cap ∧ (rb.push x).buf.size = rb.buf.size := by
  rw [push]
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, Array.size_setIfInBounds⟩
    · exact ⟨rfl, Array.size_setIfInBounds⟩

theorem used_bound_init (cap : Nat) (dummy : α) :
    (empty cap dummy).used ≤ cap ∧ (empty cap dummy).buf.size = cap := by
  simp [empty, Array.size_replicate]

end RingBuffer

/-! ### 数组唯一性工具（本版核心库未提供 Array.Nodup，这里基于 List.Nodup 定义） -/

/-- 数组无重复元素。 -/
def Unique (a : Array α) : Prop := a.toList.Nodup

theorem unique_range (n : Nat) : Unique (Array.range n) := by
  simp [Unique, Array.toList_range, List.nodup_range]

theorem unique_push_of_not_mem {a : Array α} {x : α}
    (hu : Unique a) (hx : x ∉ a) : Unique (a.push x) := by
  have hl : x ∉ a.toList := by
    intro h
    exact hx (Array.mem_toList_iff.mp h)
  have : (a.toList ++ [x]).Nodup := by
    simp only [List.Nodup, List.pairwise_append]
    constructor
    · exact hu
    · constructor
      · simp
      · intro y hy z hz
        have hz' : z = x := by simpa using hz
        rw [hz']
        intro heq
        rw [heq] at hy
        exact hl hy
  simpa [Unique, Array.push_toList] using this

theorem unique_pop (a : Array α) (hu : Unique a) : Unique a.pop := by
  simp only [Unique]
  exact (List.dropLast_sublist a.toList).nodup hu

/-- 数组 pop 的成员关系：pop 后仍在的元素原本就在。 -/
theorem mem_pop {a : Array α} {x : α} (h : x ∈ a.pop) : x ∈ a := by
  rw [← Array.mem_toList_iff] at h ⊢
  exact (List.dropLast_sublist a.toList).subset h

/-- 弹出的栈顶元素不在剩余栈中（无重复前提下）。 -/
theorem back_not_mem_pop {a : Array α} (hu : Unique a) {x : α}
    (h : a.back? = some x) : x ∉ a.pop := by
  rcases Array.back?_eq_some_iff.mp h with ⟨ys, rfl⟩
  have hnd : (ys.push x).toList.Nodup := hu
  intro hmem
  have hxinList : x ∈ ((ys.push x).pop).toList := by
    have hiff : ∀ (z : α), z ∈ ((ys.push x).pop).toList ↔ z ∈ (ys.push x).pop :=
      fun z => Array.mem_toList_iff
    exact (hiff x).mpr hmem
  have hsub : List.Sublist ((ys.push x).pop).toList (ys.push x).toList :=
    List.dropLast_sublist _
  have hxin2 : x ∈ (ys.push x).toList := hsub.subset hxinList
  rw [Array.push_toList] at hnd
  simp only [List.Nodup, List.pairwise_append] at hnd
  -- dropLast 去掉的恰好是末尾的 x，故 hxinList 意味着 x 也在前缀 ys.toList 中
  have hlast : (ys.push x).toList.dropLast = ys.toList := by
    simp [Array.push_toList]
  have hxin3 : x ∈ ys.toList := by
    rw [← hlast]
    exact hxinList
  -- Nodup 要求追加的 x 不在前缀 ys.toList 中，矛盾
  have hnotin : x ∉ ys.toList := fun h => hnd.2.2 x h x (by simp) rfl
  exact hnotin hxin3

/-- 已知栈顶 x 弹出后，元素 b 留在 pop 结果中，当且仅当它原本就在栈中且不是 x。 -/
theorem pop_mem_iff {a : Array α} {x b : α} (hu : Unique a)
    (hback : a.back? = some x) :
    b ∈ a.pop ↔ b ∈ a ∧ b ≠ x := by
  constructor
  · intro hb
    exact ⟨mem_pop hb, fun heq => back_not_mem_pop hu hback (heq ▸ hb)⟩
  · rintro ⟨hin, hne⟩
    rcases Array.back?_eq_some_iff.mp hback with ⟨ys, hys⟩
    rw [hys] at hin
    rw [hys, Array.pop_push]
    rw [Array.mem_push] at hin
    rcases hin with (h | rfl)
    · exact h
    · exact False.elim (hne rfl)

/-! ### 状态不变量 -/

namespace State

/-- ownerOf 与直接索引一致（在范围内时）。 -/
theorem ownerOf_lt (s : State) {bin : BinId} (hb : bin < s.nbin) (hs : s.owner.size = s.nbin) :
    s.ownerOf bin = s.owner[bin]'(by rw [hs]; exact hb) := by
  rw [ownerOf]
  rw [dif_pos (by rw [hs]; exact hb)]

/-- 越界时 ownerOf 为 none。 -/
theorem ownerOf_ge (s : State) {bin : BinId} (hb : bin ≥ s.nbin) (hs : s.owner.size = s.nbin) :
    s.ownerOf bin = none := by
  have hni : ¬ bin < s.owner.size := by
    rw [hs]
    exact fun hlt => Nat.not_le.mpr hlt hb
  rw [ownerOf, dif_neg hni]

/-- set! 在界内时目标位置等于新值（用 getElem? 绕过有证明依赖的重写）。 -/
private theorem getElem_setIfInBounds (a : Array α) {i : Nat} (hi : i < a.size) (v : α) :
    (a.set! i v)[i]? = some v := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, if_pos hi]

/-- set! 后其它位置的值不变（用 getElem? 绕过有证明依赖的重写）。 -/
private theorem getElem_setIfInBounds_other (a : Array α) {i j : Nat}
    (_hi : i < a.size) (hj : j < a.size) (hne : j ≠ i) (v : α) :
    (a.set! i v)[j]? = some (a[j]'(hj)) := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  have hne' : i ≠ j := Ne.symm hne
  rw [if_neg hne']
  exact Array.getElem?_eq_getElem hj

/-- ownerOf 展开为带界索引（用于绕过重写 motive 问题）。 -/
private theorem ownerOf_unfold (s : State) (bin : BinId) (h : bin < s.owner.size) :
    s.ownerOf bin = s.owner[bin]'(h) := by
  rw [ownerOf, dif_pos h]

/-- 若状态 t 的 owner 数组是在 bin 处改写过的，则 t 对 bin 的 ownerOf 等于新值。 -/
theorem ownerOf_update_eq (s t : State) (bin : BinId) (hb : bin < s.nbin)
    (v : Option (OrderId × Gen)) (hs : s.owner.size = s.nbin)
    (hto : t.owner = s.owner.set! bin v) (htn : t.nbin = s.nbin) :
    t.ownerOf bin = v := by
  have hset : (s.owner.set! bin v).size = s.owner.size := Array.size_setIfInBounds
  have hsz : t.owner.size = t.nbin := by
    calc
      t.owner.size = (s.owner.set! bin v).size := by rw [hto]
      _ = s.owner.size := hset
      _ = s.nbin := hs
      _ = t.nbin := htn.symm
  have htb : bin < t.owner.size := by rw [hsz, htn]; exact hb
  have hq : t.owner[bin]? = some v := by
    rw [hto]
    exact getElem_setIfInBounds s.owner (by rw [hs]; exact hb) v
  have hq2 : some (t.owner[bin]'(htb)) = some v :=
    (Array.getElem?_eq_getElem htb).symm.trans hq
  have hget : t.owner[bin]'(htb) = v := Option.some_inj.mp hq2
  exact (ownerOf_unfold t bin htb).trans hget

/-- 若状态 t 的 owner 数组是在 i 处改写过的，则其它箱位 j 的 ownerOf 与 s 相同。 -/
theorem ownerOf_update_other (s t : State) {i j : BinId} (hi : i < s.nbin) (hne : j ≠ i)
    (v : Option (OrderId × Gen)) (hs : s.owner.size = s.nbin)
    (hto : t.owner = s.owner.set! i v) (htn : t.nbin = s.nbin) :
    t.ownerOf j = s.ownerOf j := by
  have hset : (s.owner.set! i v).size = s.owner.size := Array.size_setIfInBounds
  have hsz : t.owner.size = t.nbin := by
    calc
      t.owner.size = (s.owner.set! i v).size := by rw [hto]
      _ = s.owner.size := hset
      _ = s.nbin := hs
      _ = t.nbin := htn.symm
  by_cases hj : j < s.nbin
  · have htj : j < t.owner.size := by rw [hsz, htn]; exact hj
    have hsj : j < s.owner.size := by rw [hs]; exact hj
    have hq : t.owner[j]? = some (s.owner[j]'(hsj)) := by
      rw [hto]
      exact getElem_setIfInBounds_other s.owner (by rw [hs]; exact hi)
        (by rw [hs]; exact hj) hne v
    have hq2 : some (t.owner[j]'(htj)) = some (s.owner[j]'(hsj)) :=
      (Array.getElem?_eq_getElem htj).symm.trans hq
    have hget : t.owner[j]'(htj) = s.owner[j]'(hsj) := Option.some_inj.mp hq2
    exact (ownerOf_unfold t j htj).trans
      (hget.trans (ownerOf_unfold s j hsj).symm)
  · have hsj : j ≥ s.nbin := Nat.le_of_not_lt hj
    have htj : j ≥ t.nbin := by rw [htn]; exact hsj
    rw [ownerOf_ge t htj hsz, ownerOf_ge s hsj hs]

/-- markReject 不改写任何箱位登记。 -/
theorem ownerOf_markReject (s : State) (order : OrderId) (r : RejectReason) (bin : BinId) :
    (s.markReject order r).ownerOf bin = s.ownerOf bin := by
  rfl

/--
状态合法性。所有可达状态都满足，见 `valid_init` 与 `valid_step`。
-/
structure Valid (s : State) : Prop where
  /-- 两个按箱位索引的数组长度都等于 nbin -/
  sizes : s.owner.size = s.nbin ∧ s.gen.size = s.nbin
  /-- 自由栈无重复 -/
  freeUnique : Unique s.free
  /-- 自由栈只放合法箱位 -/
  freeInRange : ∀ bin ∈ s.free, bin < s.nbin
  /-- 自由栈恰好是「无人持有」的箱位 -/
  freeIff : ∀ bin < s.nbin, bin ∈ s.free ↔ s.ownerOf bin = none
  /-- active 恰好是持有箱位的订单集合 -/
  activeIff : ∀ o, s.active.contains o ↔
    ∃ bin < s.nbin, ∃ g, s.ownerOf bin = some (o, g)
  /-- 被持有的箱位只登记一次：不同箱位不可能属于同一订单 -/
  ownerInjective : ∀ i j, i < s.nbin → j < s.nbin → ∀ o gi gj,
    s.ownerOf i = some (o, gi) → s.ownerOf j = some (o, gj) → i = j
  /-- 占用计数：活跃订单数 + 空闲箱位数 = 箱位总数 -/
  count : s.active.size + s.free.size = s.nbin
  /-- 撤销环有界 -/
  revBound : s.rev.used ≤ s.rev.cap ∧ s.rev.buf.size = s.rev.cap

/-- 同一箱位在任意前缀处理结束后至多属于一个订单：它的 owner 槽是唯一事实来源。 -/
theorem atMostOneOwner (s : State) (_hv : Valid s) (bin : BinId) (_hb : bin < s.nbin)
    (o₁ o₂ : OrderId) (g₁ g₂ : Gen)
    (h₁ : s.ownerOf bin = some (o₁, g₁)) (h₂ : s.ownerOf bin = some (o₂, g₂)) :
    o₁ = o₂ ∧ g₁ = g₂ := by
  have heq : some (o₁, g₁) = some (o₂, g₂) := h₁.symm.trans h₂
  have : (o₁, g₁) = (o₂, g₂) := by
    exact Option.some_inj.mp heq
  exact Prod.ext_iff.mp this

/-! TreeSet / BEq 桥接引理 -/

private theorem active_insert_iff (t : TreeSet OrderId) (o o' : OrderId) :
    (t.insert o).contains o' ↔ o' = o ∨ t.contains o' := by
  have h : (t.insert o).contains o' ↔ compare o o' = .eq ∨ o' ∈ t := by
    rw [TreeSet.mem_iff_contains.symm, TreeSet.mem_insert]
  rw [h]
  have h2 : compare o o' = .eq ↔ o = o' := compare_eq_iff_eq (a := o) (b := o')
  rw [h2, ← TreeSet.mem_iff_contains]
  constructor
  · rintro (heq | hin)
    · exact Or.inl heq.symm
    · exact Or.inr hin
  · rintro (heq | hin)
    · exact Or.inl heq.symm
    · exact Or.inr hin

private theorem active_erase_iff (t : TreeSet OrderId) (o o' : OrderId) :
    (t.erase o).contains o' ↔ o' ≠ o ∧ t.contains o' := by
  have h : (t.erase o).contains o' ↔ compare o o' ≠ .eq ∧ o' ∈ t := by
    rw [TreeSet.mem_iff_contains.symm, TreeSet.mem_erase]
  rw [h]
  have h3 : compare o o' = .eq ↔ o = o' := compare_eq_iff_eq (a := o) (b := o')
  have h2 : compare o o' ≠ .eq ↔ o' ≠ o := by
    constructor
    · intro hne heq
      exact hne (h3.mpr heq.symm)
    · intro hne heq
      exact hne (h3.mp heq).symm
  rw [h2, ← TreeSet.mem_iff_contains]

/-- 拒绝分支只改撤销环与计数器，不变量其余部分原样保持。 -/
private theorem reject_preserves (s : State) (hv : Valid s) (order : OrderId)
    (r : RejectReason) : Valid (s.markReject order r) := by
  let mr := s.markReject order r
  have hcap : mr.rev.cap = s.rev.cap := (RingBuffer.cap_push s.rev _).1
  have hbuf : mr.rev.buf.size = s.rev.buf.size := (RingBuffer.cap_push s.rev _).2
  have h1 : mr.rev.used ≤ mr.rev.cap := by
    rw [hcap]
    exact RingBuffer.used_le_cap s.rev _ hv.revBound.1
  have h2 : mr.rev.buf.size = mr.rev.cap := by
    rw [hbuf, hcap]
    exact hv.revBound.2
  exact { hv with revBound := ⟨h1, h2⟩ }

/-! 初始状态 -/

/-- init 的 owner 数组每槽都是 none。 -/
private theorem init_ownerOf (nbin revCap : Nat) (bin : BinId) :
    (init nbin revCap).ownerOf bin = none := by
  rw [State.init, ownerOf]
  split
  · rw [Array.getElem_replicate]
    <;> simp
  · rfl

theorem valid_init (nbin revCap : Nat) : Valid (init nbin revCap) := by
  have hfree : (init nbin revCap).free = Array.range nbin := by
    simp [State.init]
  have hactive : (init nbin revCap).active = ∅ := by
    simp [State.init]
  constructor
  · simp [State.init, Array.size_replicate]
  · exact unique_range nbin
  · intro b hb
    have h : b ∈ (Array.range nbin).toList := Array.mem_toList_iff.mpr hb
    rw [Array.toList_range] at h
    exact List.mem_range.mp h
  · intro b hb
    constructor
    · intro _
      exact init_ownerOf nbin revCap b
    · intro _
      rw [hfree]
      have h : b ∈ (Array.range nbin).toList := by
        rw [Array.toList_range]; exact List.mem_range.mpr hb
      exact Array.mem_toList_iff.mp h
  · intro o
    rw [hactive, TreeSet.contains_emptyc]
    constructor
    · simp
    · rintro ⟨b, hb, g, h⟩
      rw [init_ownerOf nbin revCap b] at h
      simp at h
  · intro i j hi hj o _ _ hi2 _
    rw [init_ownerOf nbin revCap i] at hi2
    simp at hi2
  · simp [State.init, hactive, TreeSet.size_emptyc]
  · exact RingBuffer.used_bound_init revCap _

/-! step 保持不变量 -/

theorem valid_step (s : State) (hv : Valid s) (e : Event) :
    Valid (s.step e).1 := by
  have hs := hv.sizes
  match e with
  | .alloc order =>
    by_cases hdup : s.active.contains order
    · have hstep : s.step (.alloc order) =
          (s.markReject order .duplicateAlloc, .rejected .duplicateAlloc) := by
        simp [State.step, hdup]
      rw [hstep]
      exact reject_preserves s hv order .duplicateAlloc
    · have hfalse : s.active.contains order = false := by
        exact Bool.eq_false_iff.mpr hdup
      by_cases hempty : s.free = #[]
      · have hstep : s.step (.alloc order) =
            (s.markReject order .noFreeBin, .rejected .noFreeBin) := by
          simp [State.step, hempty, if_neg hdup]
        rw [hstep]
        exact reject_preserves s hv order .noFreeBin
      · have hsome : s.free.back?.isSome := Array.back?_isSome.mpr hempty
        rcases Option.isSome_iff_exists.mp hsome with ⟨bin, hbin⟩
        have hbinFree : bin ∈ s.free := Array.mem_of_back? hbin
        have hbinRange : bin < s.nbin := hv.freeInRange bin hbinFree
        have hnotheld : s.ownerOf bin = none := (hv.freeIff bin hbinRange).mp hbinFree
        have hnewOrder : ¬ s.active.contains order := hdup
        let g : Gen := s.gen[bin]! + 1
        let sNew : State :=
          { s with owner := s.owner.set! bin (some (order, g)),
                   gen := s.gen.set! bin g,
                   free := s.free.pop,
                   active := s.active.insert order,
                   processed := s.processed + 1 }
        have hstep : s.step (.alloc order) = (sNew, .allocated bin g) := by
          simp only [State.step, sNew, g, if_neg hdup, hbin]
        have hgoal : (s.step (.alloc order)).1 = sNew :=
          congrArg Prod.fst hstep
        have hown : sNew.owner = s.owner.set! bin (some (order, g)) := rfl
        have hgen : sNew.gen = s.gen.set! bin g := rfl
        have hfree : sNew.free = s.free.pop := rfl
        have hact : sNew.active = s.active.insert order := rfl
        have hn : sNew.nbin = s.nbin := rfl
        have hbinNotInRest : bin ∉ s.free.pop := back_not_mem_pop hv.freeUnique hbin
        have hrestInRange : ∀ b ∈ s.free.pop, b < s.nbin := fun b hb =>
          hv.freeInRange b (mem_pop hb)
        rw [hgoal]
        constructor
        · exact ⟨by
            show (s.owner.set! bin (some (order, g))).size = sNew.nbin
            rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hn, hs.1],
          by
            show (s.gen.set! bin g).size = sNew.nbin
            rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hn, hs.2]⟩
        · rw [hfree]; exact unique_pop s.free hv.freeUnique
        · rw [hfree]; exact hrestInRange
        · intro b hb
          by_cases heq : b = bin
          · rw [heq]
            constructor
            · intro h; exact False.elim (hbinNotInRest h)
            · intro h
              rw [ownerOf_update_eq s sNew bin hbinRange _ hs.1 hown hn] at h
              simp at h
          · have hne : b ≠ bin := heq
            have hget : sNew.ownerOf b = s.ownerOf b :=
              ownerOf_update_other s sNew hbinRange hne _ hs.1 hown hn
            rw [hget, hfree, pop_mem_iff (a := s.free) (x := bin) (b := b)
              hv.freeUnique hbin]
            have hiff : b ∈ s.free ↔ s.ownerOf b = none := hv.freeIff b hb
            constructor
            · intro h; exact hiff.mp h.1
            · intro h; exact ⟨hiff.mpr h, hne⟩
        · intro o
          rw [hact, active_insert_iff, hv.activeIff]
          constructor
          · rintro (rfl | ⟨b, hb, gg, hb2⟩)
            · exact ⟨bin, hbinRange, g,
                ownerOf_update_eq s sNew bin hbinRange _ hs.1 hown hn⟩
            · exact ⟨b, hb, gg, by
                have hne : b ≠ bin := by
                  intro heq
                  rw [heq] at hb2
                  have : s.ownerOf bin = some (o, gg) := hb2
                  rw [hnotheld] at this
                  exact Option.noConfusion this
                rw [ownerOf_update_other s sNew hbinRange hne _ hs.1 hown hn]
                exact hb2⟩
          · rintro ⟨b, hb, gg, hb2⟩
            by_cases heq : b = bin
            · left
              have hup : sNew.ownerOf bin = some (o, gg) := by
                rw [heq] at hb2; exact hb2
              have hinj : (order, g) = (o, gg) :=
                Option.some_inj.mp ((ownerOf_update_eq s sNew bin hbinRange _ hs.1 hown hn).symm.trans hup)
              exact (Prod.ext_iff.mp hinj).1.symm
            · right
              refine ⟨b, hb, gg, ?_⟩
              have hne : b ≠ bin := heq
              exact (ownerOf_update_other s sNew hbinRange hne _ hs.1 hown hn).symm ▸ hb2
        · intro i j hi hj o gi gj hi1 hj1
          by_cases hiBin : i = bin
          · rw [hiBin, ownerOf_update_eq s sNew bin hbinRange _ hs.1 hown hn] at hi1
            have hinj : (order, g) = (o, gi) := Option.some_inj.mp hi1
            have ho : order = o := (Prod.ext_iff.mp hinj).1
            by_cases hjBin : j = bin
            · rw [hjBin, hiBin]
            · rw [ownerOf_update_other s sNew hbinRange hjBin _ hs.1 hown hn] at hj1
              have : s.active.contains o :=
                (hv.activeIff o).mpr ⟨j, hj, gj, hj1⟩
              rw [ho.symm] at this
              exact False.elim (hnewOrder this)
          · have hjBin : j ≠ bin := by
              intro heq
              rw [heq] at hj1
              rw [ownerOf_update_eq s sNew bin hbinRange _ hs.1 hown hn] at hj1
              have hinj : (order, g) = (o, gj) := Option.some_inj.mp hj1
              have ho : order = o := (Prod.ext_iff.mp hinj).1
              have hio : sNew.ownerOf i = s.ownerOf i :=
                ownerOf_update_other s sNew hbinRange hiBin _ hs.1 hown hn
              have hiold : s.ownerOf i = some (o, gi) := hio ▸ hi1
              have : s.active.contains o :=
                (hv.activeIff o).mpr ⟨i, hi, gi, hiold⟩
              rw [ho.symm] at this
              exact hnewOrder this
            rw [ownerOf_update_other s sNew hbinRange hiBin _ hs.1 hown hn] at hi1
            rw [ownerOf_update_other s sNew hbinRange hjBin _ hs.1 hown hn] at hj1
            exact hv.ownerInjective i j hi hj o gi gj hi1 hj1
        · have hszins : (s.active.insert order).size = s.active.size + 1 := by
            rw [TreeSet.size_insert, hfalse]
            rfl
          have hcount0 : s.active.size + s.free.size = s.nbin := hv.count
          rw [hact, hszins, hfree, Array.size_pop]
          have hfs : 0 < s.free.size :=
            Array.size_pos_iff.mpr (fun h => hempty h)
          omega
        · exact hv.revBound
  | .release bin order g =>
    by_cases hbad : bin ≥ s.nbin
    · have ho : s.ownerOf bin = none := ownerOf_ge s hbad hs.1
      have hle : s.nbin ≤ bin := hbad
      have hstep : s.step (.release bin order g) =
          (s.markReject order .badBin, .rejected .badBin) := by
        simp [State.step, ho, hle]
      have hgoal : (s.step (.release bin order g)).1 = s.markReject order .badBin :=
        congrArg Prod.fst hstep
      rw [hgoal]
      exact reject_preserves s hv order .badBin
    · have hb : bin < s.nbin := Nat.lt_of_not_le hbad
      by_cases hnone : s.ownerOf bin = none
      · have hnle : ¬ bin ≥ s.nbin := Nat.not_le.mpr hb
        have hstep : s.step (.release bin order g) =
            (s.markReject order .notHeld, .rejected .notHeld) := by
          simp [State.step, hnone, hnle]
        have hgoal : (s.step (.release bin order g)).1 = s.markReject order .notHeld :=
          congrArg Prod.fst hstep
        rw [hgoal]
        exact reject_preserves s hv order .notHeld
      · have hex : ∃ (p : OrderId × Gen), s.ownerOf bin = some p :=
          Option.ne_none_iff_exists'.mp hnone
        rcases hex with ⟨⟨cur, cg⟩, hcur⟩
        by_cases howner : cur != order
        · have hstep : s.step (.release bin order g) =
              (s.markReject order .wrongOwner, .rejected .wrongOwner) := by
            simp [State.step, hcur, howner]
          have hgoal : (s.step (.release bin order g)).1 = s.markReject order .wrongOwner :=
            congrArg Prod.fst hstep
          rw [hgoal]
          exact reject_preserves s hv order .wrongOwner
        · have hcurEq : cur = order := by
            have hbe : ¬(cur != order) := howner
            simp only [bne_iff_ne] at hbe
            exact Classical.byContradiction hbe
          by_cases hgen : cg != g
          · have hstep : s.step (.release bin order g) =
                (s.markReject order .staleGen, .rejected .staleGen) := by
              simp [State.step, hcur, howner, hgen]
            have hgoal : (s.step (.release bin order g)).1 = s.markReject order .staleGen :=
              congrArg Prod.fst hstep
            rw [hgoal]
            exact reject_preserves s hv order .staleGen
          · have hgEq : cg = g := by
              have hbe : ¬(cg != g) := hgen
              simp only [bne_iff_ne] at hbe
              exact Classical.byContradiction hbe
            let sNew : State :=
              { s with owner := s.owner.set! bin none,
                       free := s.free.push bin,
                       active := s.active.erase order,
                       processed := s.processed + 1 }
            have hstep : s.step (.release bin order g) = (sNew, .released bin) := by
              simp only [State.step, sNew, hcur, if_neg howner, if_neg hgen]
            have hgoal : (s.step (.release bin order g)).1 = sNew :=
              congrArg Prod.fst hstep
            have hown : sNew.owner = s.owner.set! bin none := rfl
            have hfree : sNew.free = s.free.push bin := rfl
            have hact : sNew.active = s.active.erase order := rfl
            have hn : sNew.nbin = s.nbin := rfl
            have hbinNotFree : bin ∉ s.free := by
              intro h
              have : s.ownerOf bin = none := (hv.freeIff bin hb).mp h
              exact hnone this
            have hcur' : s.ownerOf bin = some (order, cg) := by
              rw [hcurEq] at hcur; exact hcur
            rw [hgoal]
            constructor
            · exact ⟨by
                show (s.owner.set! bin none).size = sNew.nbin
                rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hn, hs.1], hs.2⟩
            · rw [hfree]; exact unique_push_of_not_mem hv.freeUnique hbinNotFree
            · intro b hb2
              have hmem : b ∈ s.free.push bin := hfree ▸ hb2
              have : b ∈ s.free.push bin ↔ b ∈ s.free ∨ b = bin := Array.mem_push
              rw [this] at hmem
              rcases hmem with (h | hbeq)
              · exact hv.freeInRange b h
              · rw [hbeq]; exact hb
            · intro b hb2
              by_cases heq : b = bin
              · have hnn : sNew.ownerOf b = none := by
                  rw [heq]
                  exact ownerOf_update_eq s sNew bin hb _ hs.1 hown hn
                have hbinFree : b ∈ sNew.free := by
                  rw [hfree, heq, Array.mem_push]
                  exact Or.inr rfl
                constructor
                · intro h; exact hnn
                · intro h; exact hbinFree
              · have hne : b ≠ bin := heq
                have hget : sNew.ownerOf b = s.ownerOf b :=
                  ownerOf_update_other s sNew hb hne _ hs.1 hown hn
                have : b ∈ sNew.free ↔ b ∈ s.free := by
                  rw [hfree]
                  simp [Array.mem_push, hne]
                rw [hget, this]
                exact hv.freeIff b hb2
            · intro o
              rw [hact, active_erase_iff, hv.activeIff]
              constructor
              · rintro ⟨hne, ⟨b, hbb, gg, hb2⟩⟩
                refine ⟨b, hbb, gg, ?_⟩
                by_cases heq : b = bin
                · have hne2 : b ≠ bin := by
                    intro h
                    rw [h] at hb2
                    have hcur2 : s.ownerOf bin = some (o, gg) := hb2
                    have hinj : (order, cg) = (o, gg) :=
                      Option.some_inj.mp (hcur'.symm.trans hcur2)
                    exact hne (Prod.ext_iff.mp hinj).1.symm
                  exact False.elim (hne2 heq)
                · have hupd : sNew.ownerOf b = s.ownerOf b :=
                    ownerOf_update_other s sNew hb heq _ hs.1 hown hn
                  exact hupd.trans hb2
              · rintro ⟨b, hbb, gg, hb2⟩
                have hne : o ≠ order := by
                  intro heq
                  by_cases hbeq : b = bin
                  · have hnew : sNew.ownerOf b = none := by
                      rw [hbeq]
                      exact ownerOf_update_eq s sNew bin hb _ hs.1 hown hn
                    exact Option.noConfusion (hnew.symm.trans hb2)
                  · have hupd : sNew.ownerOf b = s.ownerOf b :=
                      ownerOf_update_other s sNew hb hbeq _ hs.1 hown hn
                    have hbold : s.ownerOf b = some (o, gg) := hupd ▸ hb2
                    have h2 : s.active.contains o :=
                      (hv.activeIff o).mpr ⟨b, hbb, gg, hbold⟩
                    rw [heq] at h2
                    have h3 : s.ownerOf b = some (order, gg) := by
                      rw [heq] at hbold; exact hbold
                    have hbinb : bin = b :=
                      hv.ownerInjective bin b hb hbb order cg gg hcur' h3
                    exact hbeq hbinb.symm
                have hbold2 : s.ownerOf b = some (o, gg) :=
                  if hbeq : b = bin then by
                    have hnew : sNew.ownerOf b = none := by
                      rw [hbeq]
                      exact ownerOf_update_eq s sNew bin hb _ hs.1 hown hn
                    exact False.elim (Option.noConfusion (hnew.symm.trans hb2))
                  else
                    have hupd : sNew.ownerOf b = s.ownerOf b :=
                      ownerOf_update_other s sNew hb hbeq _ hs.1 hown hn
                    hupd ▸ hb2
                exact ⟨hne, ⟨b, hbb, gg, hbold2⟩⟩
            · intro i j hi hj o gi gj hi1 hj1
              by_cases hiBin : i = bin
              · rw [hiBin, ownerOf_update_eq s sNew bin hb _ hs.1 hown hn] at hi1
                exact Option.noConfusion hi1.symm
              · by_cases hjBin : j = bin
                · rw [hjBin, ownerOf_update_eq s sNew bin hb _ hs.1 hown hn] at hj1
                  exact Option.noConfusion hj1.symm
                · rw [ownerOf_update_other s sNew hb hiBin _ hs.1 hown hn] at hi1
                  rw [ownerOf_update_other s sNew hb hjBin _ hs.1 hown hn] at hj1
                  exact hv.ownerInjective i j hi hj o gi gj hi1 hj1
            · have hheld : s.active.contains order := by
                rw [hv.activeIff]
                exact ⟨bin, hb, cg, hcur'⟩
              have hszer : (s.active.erase order).size = s.active.size - 1 := by
                rw [TreeSet.size_erase, hheld]
                rfl
              have hcount0 : s.active.size + s.free.size = s.nbin := hv.count
              rw [hact, hfree, Array.size_push, hszer]
              have hpos : 0 < s.active.size :=
                Classical.byContradiction fun hz => by
                  have hle : s.active.size = 0 := Nat.eq_zero_of_not_pos hz
                  have hempty : s.active.isEmpty := by
                    rw [TreeSet.isEmpty_eq_size_eq_zero, hle]
                    rfl
                  have hcf : s.active.contains order = false :=
                    TreeSet.contains_of_isEmpty hempty
                  rw [hcf] at hheld
                  contradiction
              omega
            · exact hv.revBound

/-- 任意长度的历史重放都保持合法性。 -/
theorem valid_replay (s : State) (hv : Valid s) (es : List Event) :
    Valid (replay s es) := by
  induction es generalizing s with
  | nil => exact hv
  | cons e es ih =>
    simp only [replay, List.foldl_cons]
    exact ih (s.step e).1 (valid_step s hv e)

/-! ### 迟到释放安全性 -/

/--
箱位回收后立刻重新分配给新订单，旧订单携带旧身份的迟到释放：
* 裁决一定是拒绝（wrongOwner 或 staleGen），绝不会是 released；
* 新状态除撤销环/计数器外与原状态完全相同——新订单的占用不受任何影响。
-/
theorem lateRelease_isRejected_and_preserves (s : State) (_hv : Valid s)
    (bin : BinId) (_hb : bin < s.nbin)
    (oldOrder newOrder : OrderId) (oldGen newGen : Gen)
    (hnew : s.ownerOf bin = some (newOrder, newGen))
    (hold : oldOrder ≠ newOrder ∨ oldGen ≠ newGen) :
    ∃ r : RejectReason,
      s.step (.release bin oldOrder oldGen) = (s.markReject oldOrder r, .rejected r) ∧
      (s.markReject oldOrder r).ownerOf bin = s.ownerOf bin := by
  by_cases ho : oldOrder ≠ newOrder
  · have hbeq : newOrder != oldOrder := by
      rw [bne_iff_ne]; exact ho.symm
    refine ⟨.wrongOwner, ?_⟩
    constructor
    · simp [State.step, hnew, hbeq, markReject]
    · exact ownerOf_markReject s oldOrder .wrongOwner bin
  · have hg : oldGen ≠ newGen := by
      rcases hold with (h | h)
      · exact False.elim (ho h)
      · exact h
    have hbne : newGen != oldGen := by rw [bne_iff_ne]; exact hg.symm
    have heq : newOrder = oldOrder := by
      have : oldOrder = newOrder := by
        exact Classical.byContradiction fun hne => ho hne
      exact this.symm
    refine ⟨.staleGen, ?_⟩
    constructor
    · simp [State.step, hnew, heq, hbne, markReject]
    · exact ownerOf_markReject s oldOrder .staleGen bin

/-! ### 重放与逐条接受的一致性 -/

/-- `replay` 就是 `step` 的左折叠：逐条接受与整段重放是同一个函数。 -/
theorem replay_eq_foldl_step (s : State) (es : List Event) :
    replay s es = es.foldl (fun s e => (s.step e).1) s := by
  rfl

/-- 重放结果只取决于事件序列本身：拆成两段重放等于合并重放。 -/
theorem replay_append (s : State) (es₁ es₂ : List Event) :
    replay (replay s es₁) es₂ = replay s (es₁ ++ es₂) := by
  induction es₁ generalizing s with
  | nil => simp [replay]
  | cons e es ih =>
    simp [replay, List.foldl_cons, ih]

/-- 单条事件无论走 `replay` 还是 `step`，结果状态相同。 -/
theorem replay_singleton_eq_step (s : State) (e : Event) :
    replay s [e] = (s.step e).1 := by
  simp [replay]

/-! ### 资源有界性 -/

/--
状态占用与已处理事件数无关的结构性界：
* 按箱位的两个数组长度恒为 nbin；
* 自由栈长度不超过 nbin；
* 活跃订单数不超过 nbin（每个活跃订单独占一个箱位）；
* 撤销环物理长度恒为 revCap，有效记录不超过 revCap。
-/
theorem bound (s : State) (hv : Valid s) :
    s.owner.size = s.nbin ∧
    s.gen.size = s.nbin ∧
    s.free.size ≤ s.nbin ∧
    s.active.size ≤ s.nbin ∧
    s.rev.buf.size = s.rev.cap ∧
    s.rev.used ≤ s.rev.cap := by
  have hcount := hv.count
  exact ⟨hv.sizes.1, hv.sizes.2, by omega, by omega, hv.revBound.2, hv.revBound.1⟩

end State
end BinAllocator
