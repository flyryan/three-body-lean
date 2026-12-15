module

public import ThreeBody.SpaceFlyoutCurvature

/-! # Curvature of the separation along the invariant line -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- Exterior contribution to the C−B acceleration. -/
def disturbance (M : Masses) (P : Triple3) :=
  Detection.attraction M • (pull (P.2.1-P.1)-pull (P.2.2-P.1))

lemma relative_accel (M : Masses) (P : Triple3) :
    pair (M.accel P) = -(gm M • pull (pair P)) + disturbance M P := by
  unfold pair Masses.accel gm disturbance Detection.attraction
  module

lemma disturbance_le (M : Masses) (hd : 0 < d) (hs : d ≤ separation P) :
    ‖disturbance M P‖ ≤ 2 * Detection.attraction M / d^2 := by
  obtain ⟨hb,hc⟩ := le_min_iff.mp hs
  have hg := Detection.positive_attraction M
  rw [disturbance,norm_smul,Real.norm_of_nonneg hg.le]
  have hh := (norm_sub_le _ _).trans (add_le_add (Newton.Tight.pull_size hd hb)
    (Newton.Tight.pull_size hd hc))
  exact (mul_le_mul_of_nonneg_left hh hg.le).trans (le_of_eq (by ring))

lemma outside_regular (hp : 0 < separation P) (hr : 0 < innerRadius P) :
    Sundman.ordinary P := by
  obtain ⟨hb,hc⟩ := lt_min_iff.mp hp
  exact (ordinary_edges _).mpr ⟨norm_pos_iff.mp hb,norm_pos_iff.mp hr,
    norm_pos_iff.mp (by rw [norm_sub_rev]; exact hc)⟩

namespace Line

lemma inward (hd : 0 < d) (hs : d ≤ separation P)
    (hp : 0 < innerRadius P) (hr : innerRadius P ≤ B)
    (hc : |c| = 1) (he : c * pair P 0 = innerRadius P) :
    c * pair (M.accel P) 0 ≤ -(gm M / B^2) + 2 * Detection.attraction M / d^2 := by
  have hext : c * disturbance M P 0 ≤ 2 * Detection.attraction M / d^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,hc,one_mul]
    exact (coord_le _).trans (disturbance_le _ hd hs)
  have hs' := div_le_div_of_nonneg_left (gm_pos M).le (pow_pos hp 2) (pow_le_pow_left₀ hp.le hr 2)
  rw [relative_accel,PiLp.add_apply,mul_add]
  refine add_le_add (le_trans ?_ (neg_le_neg hs')) hext
  rw [PiLp.neg_apply,PiLp.smul_apply,smul_eq_mul,pull,PiLp.smul_apply,smul_eq_mul]
  change c * -(gm M * ((innerRadius P ^ 3)⁻¹ * pair P 0)) ≤ _
  rw [show c * -(gm M * ((innerRadius P ^ 3)⁻¹ * pair P 0)) =
    -(gm M * ((innerRadius P ^ 3)⁻¹ * (c * pair P 0))) by ring,he]
  exact le_of_eq (by field_simp)

lemma bending (A : Flight M e D f) (ht : t ∈ D) (hi : Inline (f t))
    (hd : 0 < d) (hs : d ≤ separation (f t)) (hp : 0 < innerRadius (f t))
    (hr : innerRadius (f t) ≤ B) :
    DifferentiableAt ℝ (fun s => |coord f s|) t ∧
    ∃ a, HasDerivAt (deriv (fun s => |coord f s|)) a t ∧
      a ≤ -(gm M / B^2) + 2 * Detection.attraction M / d^2 := by
  have ho := outside_regular (hd.trans_le hs) hp
  have hu := (coord_deriv ((A.laws _ ht).regular ho).2.1.hasDerivAt).differentiableAt
  have hh := coord_abs hi
  obtain ⟨hv,c,hc,he,ha⟩ := orientation hu (hp.trans_eq hh.symm) (coord_rate A ht ho)
  exact ⟨hv,_,ha,inward hd hs hp hr hc (he.trans hh)⟩

end Line

end Ejection
end Tidal

end ThreeBody.Space
