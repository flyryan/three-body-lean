module

public import ThreeBody.SpatialSizeWindow

/-! # A size bound guarantees enough time in the regularized motion -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

theorem floor_corridor (H : Run M e z) (ha : 0 < a) (hw : Floor M e z T a) :
    Corridor M e z T (guardAt M e T a (z 0)) := by
  have hd := clearance_pos M ha
  intro s hs
  rw [globe_time] at hs
  set u := access M e z s
  change guardAt M e T a (z 0) ≤ height (z u) (clock M e z u) ∧
    guardAt M e T a (z 0) ≤ barrier (pack (z u) (clock M e z u))
  rcases le_total 0 u with hu|hu
  · have hc := hs.2.trans (max_le (abs_nonneg _) (le_abs_self _))
    have hp := guard_forward H hu hc hd (fun v hv => perimeter_of_size H
      (hw _ ⟨(min_le_left _ _).trans (H.clock_nn hv.1),(H.increasing.monotone hv.2).trans hs.2⟩))
    exact ⟨(min_le_left _ _).trans hp.1,(min_le_left _ _).trans hp.2⟩
  have hc : clock M e (rewind z) (-u) ≤ |T| := by
    rw [clock_rewind,neg_neg]
    exact neg_le.mpr ((le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hs.1)
  have hp : ∀ v ∈ Icc 0 (-u), 8*clearance M a ≤ R (rewind z v) := by
    intro v hv
    rw [rewind,R_rev]
    refine perimeter_of_size H (hw _ ⟨hs.1.trans (H.increasing.monotone (le_neg.mpr hv.2)),?_⟩)
    have h := H.increasing.monotone (neg_nonpos.mpr hv.1)
    rw [clock_zero] at h
    exact h.trans (le_max_left _ _)
  have h := guard_forward H.past (neg_nonneg.mpr hu) hc hd hp
  simp only [clock_rewind,rewind,neg_zero,neg_neg,pack_formula,height,sizeSq_rev,R_rev,neg_sq] at h
  rw [pack_formula]
  exact ⟨(min_le_right _ _).trans h.1,(min_le_right _ _).trans h.2⟩

theorem floor_control (H : Run M e z) (ha : 0 < a) (hw : Floor M e z T a) :
    let b := guardAt M e T a (z 0)
    Controlled M e z T b (reach M e |T| b) :=
  corridor_reaches H (guardAt_pos M _ T ha _) (floor_corridor H ha hw)

theorem floor_time (H : Run M e z) (ha : 0 < a) (hw : Floor M e z T a) :
    T ∈ lifetime M e z := by
  obtain ⟨s,hs,_⟩ := (floor_control H ha hw).target
  rw [←H.globe_range]
  exact ⟨s,hs⟩

end Horizon

end ThreeBody.Space
