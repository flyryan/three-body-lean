module

public import ThreeBody.FlyBox

/-! # A bounded primitive for the difference between the two time scales -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def radial (p : Phase) := ⟪root p,rate p⟫
def offset (p : Phase) := 2 * innerEnergy p + ⟪base p,tide p⟫
def clockCost (p : Phase) := 2 * energyLimit p + 400

lemma cost_pos (p : Phase) : 0 < clockCost p := by unfold clockCost energyLimit; positivity

namespace Run
variable {z : ℝ → Phase} (H : Run z T) (G : Leaving (z 0))
include H G

lemma radial_deriv (ht : t ∈ Icc 0 T) :
    HasDerivAt (radial ∘ z) (1 + length (z t) * offset (z t)) t := by
  have he := (H.defect_eq ht).trans G.lifted
  unfold defect at he
  convert! (H.du ht).inner ℝ (H.dw ht) using 1
  simp only [Function.comp_apply,bend,inner_add_right,real_inner_smul_right,turn_inner,
    real_inner_self_eq_norm_sq,offset,base,pow_two (root (z t))]
  unfold length at he ⊢
  linarith only [he]

lemma radial_bound (ht : t ∈ Icc 0 T) : |radial (z t)| ≤ 10 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa using mul_le_mul (H.root_bound G ht) (H.rate_bound G ht) (norm_nonneg _) (by norm_num)

lemma offset_bound (ht : t ∈ Icc 0 T) : -clockCost (z 0) ≤ offset (z t) := by
  have hh := H.far G ht
  have hw : ‖tide (z t)‖ ≤ 4 := (forces_far hh).1.trans
    (div_le_self (by norm_num) (by nlinarith only [hh.1]))
  have hb := (abs_real_inner_le_norm (base (z t)) (tide (z t))).trans
    (mul_le_mul ((base_norm _).trans_le hh.2) hw (norm_nonneg _) (by norm_num))
  unfold offset clockCost energyLimit speedLimit
  linarith only [(abs_le.mp hb).1,(abs_le.mp (H.energy_bound G ht)).1]

end Run

end ThreeBody.Release.Escape.Lift
