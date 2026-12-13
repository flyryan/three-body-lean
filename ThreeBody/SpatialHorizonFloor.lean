module

public import ThreeBody.SpatialRatio

/-! # A finite-horizon size floor from a nonzero angular component -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- An input-only lower bound for the inertia throughout a forward time interval. -/
def floorI (M : Masses) (e T j : ℝ) (p : Phase) :=
  min (inertia M p) (cutoff e j) / (j + (|radial p| + |e| * T)^2)^2 * j^2

lemma floor_pos (H : Run M e z) (hj : 0 < j) (T : ℝ) :
    0 < floorI M e T j (z 0) := by
  have h := inertia_pos H 0
  have h' := cutoff_pos e hj
  unfold floorI
  positivity

lemma ratio_lower (H : Run M e z) (hs : 0 ≤ s) (hb : clock M e z s ≤ T)
    (ha : a ≤ inertia M (z s)) (hj : 0 < j) :
    a / (j + (|radial (z 0)| + |e| * T)^2)^2 ≤ ratio M j (z s) := by
  have hr := radial_min H hs hb
  have hd : inwardSq j (radial (z s)) ≤ j + (|radial (z 0)| + |e| * T)^2 := by
    have h := pow_le_pow_left₀ (neg_nonneg.mpr (min_le_right _ (0:ℝ)))
      (neg_le.mp hr) 2
    rw [even_two.neg_pow] at h
    exact add_le_add_right h _
  have hv := inward_pos hj (radial (z s))
  rw [ratio,div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul ha (pow_le_pow_left₀ hv.le hd 2) (sq_nonneg _) (inertia_pos H s).le

/-- There is no dependence on a minimum pair distance or a count of contacts. -/
theorem inertia_floor (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hj : 0 < j) (he : j = spinFloor (z 0) x y) :
    floorI M e T j (z 0) ≤ inertia M (z t) := by
  obtain ⟨s,hs,ha,hh⟩ := last_small H ht (min_le_left _ _) (min_le_right _ _) he hj
  have hl := ratio_lower H hs.1 ((H.increasing.monotone hs.2).trans hb) ha hj
  have hv := inward_pos hj (radial (z t))
  have ha' := lt_min (inertia_pos H 0) (cutoff_pos e hj)
  have hw : j ≤ inwardSq j (radial (z t)) := le_add_of_nonneg_right (sq_nonneg _)
  refine le_trans ?_ ((le_div_iff₀ (pow_pos hv 2)).mp (hl.trans hh))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj.le hw 2) (by positivity)

def margin (M : Masses) (e T j : ℝ) (p : Phase) :=
  √(floorI M e T j p / largeMass M) / 8

lemma margin_pos (H : Run M e z) (hj : 0 < j) (T : ℝ) :
    0 < margin M e T j (z 0) :=
  div_pos (Real.sqrt_pos.mpr (div_pos (floor_pos H hj T) (large_pos M))) (by norm_num)

theorem perimeter_floor (H : Run M e z) (ht : 0 ≤ t) (hb : clock M e z t ≤ T)
    (hj : 0 < j) (he : j = spinFloor (z 0) x y) :
    8 * margin M e T j (z 0) ≤ R (z t) := by
  rw [margin,mul_div_cancel₀ _ (by norm_num : (8:ℝ) ≠ 0)]
  exact (Real.sqrt_le_iff).mpr ⟨(H.full _).1.le,(div_le_iff₀' (large_pos M)).mpr
    ((inertia_floor H ht hb hj he).trans (H.valid t).above)⟩

end Horizon

end ThreeBody.Space
