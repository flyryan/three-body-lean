module

public import ThreeBody.SpatialSqueeze
public import ThreeBody.SpatialVisit

/-! # Comparing the inward motion across isolated contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def ratio (M : Masses) (j : ℝ) (p : Phase) :=
  inertia M p / (inwardSq j (radial p))^2

lemma ratio_cont (M : Masses) (hj : 0 < j) : Continuous (ratio M j) := by
  have h : Continuous (inwardSq j) :=
    continuous_iff_continuousAt.mpr fun r => (inward_deriv j r).continuousAt
  exact (inertia_cont M).div ((h.comp radial_continuous).pow 2)
    (fun p => (pow_pos (inward_pos hj _) _).ne')

lemma ratio_mono (H : Run M e z) (hj : 0 < j) (hs : 0 ≤ s) (ht : s ≤ t)
    (ha : ∀ u ∈ Icc s t, inertia M (z u) ≤ cutoff e j)
    (he : j = spinFloor (z 0) x y) : ratio M j (z s) ≤ ratio M j (z t) := by
  apply (H.pieces t).compare hs le_rfl ht ((ratio_cont M hj).comp H.full.cont).continuousOn
  intro u hu hc
  have hd := ((inward_deriv j _).comp u (radial_rate H hc)).pow 2
  have hn := (pow_pos (inward_pos hj (radial (z u))) 2).ne'
  refine ⟨_,?_,(H.inertia_rate hc).div hd hn⟩
  apply div_nonneg _ (sq_nonneg _)
  have hk := gap H (hs.trans hu.1.le) hc x y
  rw [←he] at hk
  simpa only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply] using
    ratio_sign (inertia_pos H u) hj (tick_nn M e (z u)) (ha u (Ioo_subset_Icc_self hu)) hk

lemma radial_min (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T) :
    -( |radial (z 0)| + |e| * T) ≤ min (radial (z t)) 0 := by
  have h := H.reduced_mono le_rfl ht
  rw [reduced,reduced,clock_zero] at h
  have hp := H.clock_nn ht
  have hT := hp.trans hb
  exact le_min (by linarith only [h,neg_le_abs (radial (z 0)),
    mul_le_mul_of_nonneg_left hb (abs_nonneg e),mul_le_mul_of_nonneg_right (neg_le_abs e) hp])
    (neg_nonpos.mpr (by positivity))

lemma last_small (H : Run M e z) (ht : 0 ≤ t) (ha : a ≤ inertia M (z 0)) (ha' : a ≤ cutoff e j)
    (he : j = spinFloor (z 0) x y) (hj : 0 < j) :
    ∃ s ∈ Icc 0 t, a ≤ inertia M (z s) ∧ ratio M j (z s) ≤ ratio M j (z t) := by
  rcases le_total a (inertia M (z t)) with h|h
  · exact ⟨t,right_mem_Icc.mpr ht,h,le_rfl⟩
  obtain ⟨s,hs,h₀,hu⟩ := last_visit ((inertia_cont M).comp H.full.cont) ht h
  refine ⟨s,hs,?_,ratio_mono H hj hs.1 hs.2 (fun u hv => (hu u hv).trans ha') he⟩
  rcases h₀ with rfl|h₀
  · exact ha
  exact h₀.ge

end Horizon

end ThreeBody.Space
