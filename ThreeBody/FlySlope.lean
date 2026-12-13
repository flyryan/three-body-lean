module

public import ThreeBody.FlyTorque

/-! # A bound on radial drift when the inner angular momentum is small -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def secure (p : Phase) := 2000 / height p < |momentum p|
def slope (p : Phase) := radial p / length p

lemma radial_identity (hf : defect p = 1) :
    radial p ^ 2 + momentum p ^ 2 = length p * (1 + innerEnergy p * length p) := by
  have hh : 1 + innerEnergy p * length p = ‖rate p‖^2 := by
    unfold defect at hf; linarith only [hf]
  rw [hh]
  exact polar_identity _ _

lemma tide_small (hh : high p) : ⟪base p, tide p⟫ ≤ 1/400 := by
  have ht : ‖tide p‖ ≤ 1/40000 := by
    refine (forces_far hh).1.trans ?_
    rw [div_le_iff₀ (by nlinarith only [hh.1] : 0 < height p ^ 2)]
    nlinarith only [hh.1]
  have hg := mul_le_mul ((base_norm p).trans_le hh.2) ht (norm_nonneg _) (by norm_num)
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (hg.trans (by norm_num)))

lemma radial_decrease (hh : high p) (he : innerEnergy p ≤ -1/50) (hf : defect p = 1)
    (hj : |momentum p| ≤ length p / 20) :
    (1 + length p * offset p)*length p - radial p*(2*radial p) ≤
      -(1/100) * length p^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [sq_abs] at h
  unfold offset
  linarith only [h,radial_identity hf,sq_nonneg (radial p),sq_nonneg (length p),
    mul_le_mul_of_nonneg_right (tide_small hh) (sq_nonneg (length p)),
    mul_le_mul_of_nonneg_right he (sq_nonneg (length p))]

lemma low_spin (hB : 1 ≤ B) (hY : 320000*B ≤ height p) (hJ : ¬ secure p)
    (hl : 1/8 ≤ B * length p) : |momentum p| ≤ length p / 20 := by
  refine (le_of_not_gt hJ).trans ?_
  rw [div_le_iff₀ (show 0 < height p by linarith only [hY,hB])]
  linarith only [hl,mul_le_mul_of_nonneg_left hY (length_nn p)]

namespace Run
variable (H : Run z T) (G : Leaving (z 0))
include H G

lemma slope_falls (ht : t ∈ Icc 0 T) (hl : 0 < length (z t))
    (hj : |momentum (z t)| ≤ length (z t)/20) :
    ∃ b, HasDerivAt (slope ∘ z) b t ∧ b ≤ -(1/100) := by
  refine ⟨_,(H.radial_deriv G ht).div (H.dl ht) hl.ne',?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hl)]
  exact radial_decrease (H.far G ht) (H.bound_pair G ht).1.le
    ((H.defect_eq ht).trans G.lifted) hj

lemma slope_limited (ht : t ∈ Icc 0 T) (hB : 1 ≤ B) (hl : 1/8 ≤ B * length (z t)) :
    |slope (z t)| ≤ 80*B := by
  have hp : 0 < length (z t) := pos_of_mul_pos_right
    (by linarith only [hl] : 0 < B * length (z t)) (by linarith)
  rw [slope,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hl,H.radial_bound G ht]

end Run

end ThreeBody.Release.Escape.Lift
