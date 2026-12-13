module

public import ThreeBody.EqualFirst

/-! # When does the initially longest side always predict the middle body? -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane)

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
    rcases le_total M.m₁ M.m₃ with hw|hw
    · have hx := ha hw
      have hy := hc hx
      exact ⟨le_antisymm (hw.trans hx) hy,le_antisymm (hy.trans hw) hx⟩
    rcases le_total M.m₂ M.m₁ with hz|hz
    · have hx := hb hz
      have hy := ha hx
      exact ⟨le_antisymm (hx.trans hy) hz,le_antisymm (hz.trans hx) hy⟩
    have hx := hc (hw.trans hz)
    exact ⟨le_antisymm hz hx,le_antisymm (hx.trans (hb hx)) (hw.trans hz)⟩
  exact fun hm _ _ _ H hs => (H.order_end hm hs).longest

def FullOrder (M : Masses) := ∀ X : Bodies Plane, triangle X → scalene X →
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

theorem full_order_iff (M : Masses) : FullOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    apply (keeps_longest_iff M).mp
    intro T q v H hs
    obtain ⟨r,p,w,hp,G,hu⟩ := h (q 0) (H.rank 0 (left_mem_Ico.mpr H.time)) hs
    obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
    have ht := right_mem_Icc.mpr H.time.le
    rw [show q T = p T from hq ht]
    exact (hu T ht).longest
  exact fun hm _ hq hs => equal_through hm hq hs

end ThreeBody.Release
