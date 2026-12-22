module

public import SideOrder.Tent

/-! # Removing the choice of labels -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane xy)

open Planar

lemma SameOrder.rotate {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

lemma SameOrder.swap {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.flip X) (Relabel.flip Y) := by
  obtain ⟨ha,hb,hc⟩ := flip_sides X
  obtain ⟨hd,he,hf⟩ := flip_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  have rev {a b c d : ℝ} (hp : 0 < (a-b)*(c-d)) : 0 < (b-a)*(d-c) := by
    rw [← neg_sub a,← neg_sub c,neg_mul_neg]
    exact hp
  exact ⟨rev h.1,rev h.2.2,rev h.2.1⟩

section
variable {Q : Bodies Plane}

lemma of_cycle (h : ordered (Relabel.next M) (Relabel.cycle Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.cycle.cycle,fun t ht => (h t ht).rotate.rotate⟩

lemma of_flip (h : ordered (Relabel.reverse M) (Relabel.flip Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.reverse,fun t ht => (h t ht).swap⟩

theorem equal_sorted (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (ha : d12 Q < d13 Q) : ordered M Q :=
  launch M hq ⟨(hm.1.trans hm.2).le,hm.2.le⟩ ⟨A_pos.mpr ha,B_pos.mpr hb⟩

theorem equal_shortest (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (hc : d23 Q < d13 Q)
    (h : d12 Q ≠ d13 Q) : ordered M Q := by
  rcases h.lt_or_gt with ha|ha
  · exact (equal_sorted hm hq hb ha)
  apply of_flip
  have hh : d23 (Relabel.flip Q) < d12 (Relabel.flip Q) := by
    rw [(flip_sides Q).1,(flip_sides Q).2.1]
    exact hc
  exact (equal_sorted (M := Relabel.reverse M) ⟨hm.1.trans hm.2,hm.2.symm⟩
    (Relabel.flip_rank hq) hh ha)

theorem equal_through (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) : ordered M Q := by
  have h₁ : (Relabel.next M).m₁ = (Relabel.next M).m₂ ∧
      (Relabel.next M).m₂ = (Relabel.next M).m₃ := ⟨hm.2,(hm.1.trans hm.2).symm⟩
  have h₂ : (Relabel.next (Relabel.next M)).m₁ = (Relabel.next (Relabel.next M)).m₂ ∧
      (Relabel.next (Relabel.next M)).m₂ = (Relabel.next (Relabel.next M)).m₃ :=
    ⟨(hm.1.trans hm.2).symm,hm.1⟩
  obtain ⟨ha,hb,hc⟩ := cycle_sides Q
  obtain ⟨ha',hb',hc'⟩ := cycle_sides (Relabel.cycle Q)
  rcases h.1.lt_or_gt with h₀|h₀
  · rcases h.2.1.lt_or_gt with h₁₂|h₁₂
    · apply of_cycle
      apply of_cycle
      apply equal_shortest h₂ (Relabel.cycle_rank (Relabel.cycle_rank hq)) _ _
        (cycle_scalene (cycle_scalene h)).1
      · rwa [hb',hc,ha',hb]
      · rwa [hb',hc,hc',ha]
    exact equal_shortest hm hq h₁₂ (h₁₂.trans h₀) h.1
  rcases h.2.2.lt_or_gt with h₁₃|h₁₃
  · apply of_cycle
    apply equal_shortest h₁ (Relabel.cycle_rank hq) _ _ (cycle_scalene h).1
    · rwa [hb,ha]
    · rwa [hb,hc]
  exact equal_shortest hm hq (h₁₃.trans h₀) h₁₃ h.1

end

/-! ## The two equivalences -/

def SameLongest (X Y : Bodies E) :=
  (d23 X < d12 X → d13 X < d12 X → d23 Y < d12 Y ∧ d13 Y < d12 Y) ∧
  (d13 X < d23 X → d12 X < d23 X → d13 Y < d23 Y ∧ d12 Y < d23 Y) ∧
  (d12 X < d13 X → d23 X < d13 X → d12 Y < d13 Y ∧ d23 Y < d13 Y)

omit [InnerProductSpace ℝ E] in
lemma SameLongest.cycle {X Y : Bodies E} (h : SameLongest X Y) :
    SameLongest (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameLongest,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

omit [InnerProductSpace ℝ E] in
theorem SameOrder.longest {X Y : Bodies E} (h : SameOrder X Y) : SameLongest X Y := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold gap at ha
  have hp {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : b < a) : d < c :=
    sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr hs).le)
  have hn {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : a < b) : c < d :=
    sub_neg.mp (neg_of_mul_pos_right hh (sub_neg.mpr hs).le)
  exact ⟨fun hx hy => ⟨hn hb hx,hp ha hy⟩,fun hx hy => ⟨hn hc hx,hp hb hy⟩,
    fun hx hy => ⟨hn ha hx,hp hc hy⟩⟩

/-- This tests only drops that actually reach a collision-free first lineup. -/
def KeepsLongest (M : Masses) := ∀ (T : ℝ) (q v : ℝ → Bodies Plane),
  FirstLine M T q v → scalene (q 0) → SameLongest (q 0) (q T)

def FullOrder (M : Masses) := ∀ X : Bodies Plane, triangle X → scalene X →
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma FullOrder.keeps (h : FullOrder M) : KeepsLongest M := by
  intro T q v H hs
  obtain ⟨r,p,w,hp,G,hu⟩ := h (q 0) (H.rank 0 (left_mem_Ico.mpr H.time)) hs
  obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
  have ht := right_mem_Icc.mpr H.time.le
  rw [show q T = p T from hq ht]
  exact (hu T ht).longest

theorem KeepsLongest.cycle (h : KeepsLongest M) : KeepsLongest (Relabel.next M) := by
  intro T q v H hs
  exact (h T _ _ H.cycle.cycle (cycle_scalene (cycle_scalene hs))).cycle

theorem Upset.disproves {X : Bodies Plane} (h : Upset M X) : ¬KeepsLongest M := by
  obtain ⟨hb,hc,T,q,v,hq,H,_,he,_⟩ := h
  subst X
  intro h
  have hs : scalene (q 0) := ⟨hc.ne', (hb.trans hc).ne', hb.ne'⟩
  exact he.not_gt ((h _ _ _ H hs).1 (hb.trans hc) hc).2

lemma KeepsLongest.constraint (h : KeepsLongest M) (hm : M.m₁ ≤ M.m₃) : M.m₃ ≤ M.m₂ := by
  by_contra! hn
  obtain ⟨X,hX⟩ := open_upsets hm hn
  exact hX.self_of_nhds.disproves h

theorem keeps_longest_iff (M : Masses) :
    KeepsLongest M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    have ha : M.m₁ ≤ M.m₃ → M.m₃ ≤ M.m₂ := h.constraint
    have hb : M.m₂ ≤ M.m₁ → M.m₁ ≤ M.m₃ := h.cycle.constraint
    have hc : M.m₃ ≤ M.m₂ → M.m₂ ≤ M.m₁ := h.cycle.cycle.constraint
    -- At least one weak comparison holds. Each implies the next around the cycle.
    grind
  exact fun hm => FullOrder.keeps fun _ hq hs => equal_through hm hq hs

theorem full_order_iff (M : Masses) : FullOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ :=
  ⟨fun h => (keeps_longest_iff M).mp h.keeps, fun hm _ hq hs => equal_through hm hq hs⟩

end ThreeBody.Release
