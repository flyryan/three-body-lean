module

public import ThreeBody.SpatialPassageFaster

/-! # The growing side lengths have a common asymptotic slope -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
lemma grow {S : Triple3 → E} (hS : Tendsto (fun t => t⁻¹ • S (f t)) atTop (𝓝 W))
    (hw : 0 < ‖W‖) :
    Tendsto (fun t => ‖S (f t)‖/t) atTop (𝓝 ‖W‖) ∧
    Tendsto (fun t => ‖S (f t)‖) atTop atTop := by
  have hh : Tendsto (fun t => ‖S (f t)‖/t) atTop (𝓝 ‖W‖) := by
    apply hS.norm.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t hp
    rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,div_eq_inv_mul]
  refine ⟨hh,(hh.pos_mul_atTop hw tendsto_id).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t hp
  exact div_mul_cancel₀ _ hp.ne'

variable (g : Approach M f m C d W)
include g

lemma ray (S : Triple3 → E) (k : ℝ)
    (hs : ∀ V, S V = Flyout.offset M V + k • pair V) :
    Tendsto (fun t => t⁻¹ • S (f t)) atTop (𝓝 W) := by
  have h := (g.clock.some.outer_ray g.velocity).add ((relative_limit g).const_smul k)
  rw [smul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with t
  rw [hs,smul_add,smul_comm k]
  rfl

theorem separating :
    Tendsto (fun t => t⁻¹ • sideB (f t)) atTop (𝓝 W) ∧
    Tendsto (fun t => t⁻¹ • sideC (f t)) atTop (𝓝 W) ∧
    Tendsto (fun t => ‖sideB (f t)‖/t) atTop (𝓝 ‖W‖) ∧
    Tendsto (fun t => ‖sideC (f t)‖/t) atTop (𝓝 ‖W‖) := by
  have hb := ray g sideB (right M) (Flyout.first M)
  have hc := ray g sideC (-left M) (Flyout.second M)
  exact ⟨hb,hc,(grow hb g.leaving).1,(grow hc g.leaving).1⟩

lemma escape :
    Tendsto (fun t => ‖sideB (f t)‖) atTop atTop ∧
    Tendsto (fun t => ‖sideC (f t)‖) atTop atTop :=
  ⟨(grow (separating g).1 g.leaving).2,(grow (separating g).2.1 g.leaving).2⟩

end Tidal.Passage

end ThreeBody.Space
