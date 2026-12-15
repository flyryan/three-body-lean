module

public import ThreeBody.SpaceFlyoutRadialEnergy

/-! # The limiting energy selects a fixed Kepler frequency -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
/-- The positive parameter l encodes the limiting specific energy
−l²/2 and the mean motion l³/κ, with κ = G(b+c). -/
structure Frequency (M : Masses) (f : ℝ → Triple3) extends Leg M f where
  root : ℝ
  positive : 0 < root
  energy : Tracks 3 (instant M e f) (fun _ => -(root^2)/2)

lemma Leg.frequency (g : Leg M f) :
    ∃ (l : ℝ) (W : E), 0 < l ∧ 0 < ‖W‖ ∧ Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
      innerMass M*l^2 = outerMass M*‖W‖^2 - 2*g.e ∧
      Tracks 3 (instant M g.e f) (fun _ => -(l^2)/2) := by
  obtain ⟨W,hW,hv,_⟩ := g.tail.velocity_limit g.law
  obtain ⟨a,ha⟩ := g.central_limit
  have hh : 2*g.e < outerMass M*‖W‖^2 := g.tail.extra.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ g.tail.pace.le hv 2) (outer_pos M).le)
  have hp := inner_pos M
  let l := √((outerMass M*‖W‖^2-2*g.e)/innerMass M)
  have hz := div_pos (sub_pos.mpr hh) hp
  have hl : l^2 = (outerMass M*‖W‖^2-2*g.e)/innerMass M := Real.sq_sqrt hz.le
  refine ⟨l,W,Real.sqrt_pos.mpr hz,g.tail.pace.trans_le hv,hW,?_,?_⟩
  · rw [hl,mul_div_cancel₀ _ hp.ne']
  have hq : Tendsto (fun t => ‖jacobi M f t‖⁻¹) atTop (𝓝 0) := by
    simpa only [one_div, rho, jacobi] using
      (tendsto_const_nhds (x:=(1:ℝ))).div_atTop g.receding
  have h₀ : Tendsto (central M g.e f) atTop (𝓝 (-(l^2)/2)) := by
    have hi := ((((hq.const_mul (Detection.gravity M)).sub
      ((hW.norm.pow 2).div_const 2)).const_mul (outerMass M)).const_add g.e).div_const (innerMass M)
    have he : (g.e + outerMass M*(Detection.gravity M*0-‖W‖^2/2))/innerMass M =
        -(l^2)/2 := by rw [hl]; ring
    rw [he] at hi
    exact hi
  have he := tendsto_nhds_unique ((g.perturbation.symm.trans ha).limit (by decide)) h₀
  rw [←he]
  exact ha

lemma Leg.upgrade (g : Leg M f) :
    ∃ G : Frequency M f, G.toLeg = g ∧ ∃ W,
      Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧ 0 < ‖W‖ ∧
      innerMass M*G.root^2 = outerMass M*‖W‖^2-2*g.e := by
  obtain ⟨l,W,hl,hw,hW,he,h⟩ := g.frequency
  exact ⟨⟨g,l,hl,h⟩,rfl,W,hW,hw,he⟩

namespace Frequency
variable (g : Frequency M f)

def periodRate := g.root^3/gm M
def axis := gm M/g.root^2

lemma rate_pos : 0 < g.periodRate := div_pos (pow_pos g.positive _) (gm_pos M)
lemma axis_pos : 0 < g.axis := div_pos (gm_pos M) (sq_pos_of_pos g.positive)

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
