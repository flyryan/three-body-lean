module

public import ThreeBody.SpaceFlyoutCoulombImpactUnfold

/-! # Angular information in the variation of the stretching rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
def tideRate (M : Masses) (x y d : E) :=
  (M.G*M.m₁)*(6*⟪x,d⟫*⟪y,d⟫/‖x‖^5 +
    (3/‖x‖^5-15*⟪x,d⟫^2/‖x‖^7)*⟪x,y⟫)

def tidal (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  tide M (jacobi M f t) (rayAt f t)

lemma tide_rate_formula (M : Masses) (hx : 0 < ‖X τ‖) (hd : Y τ = d)
    (hv : HasDerivAt X y τ) (hy : HasDerivAt Y 0 τ) :
    HasDerivAt (fun t => M.G*M.m₁ *
        (3*⟪X t,Y t⟫^2/‖X t‖^5-1/‖X t‖^3)) (tideRate M (X τ) y d) τ := by
  have hn := Burrau.radial_rate hx hv
  have hh := hv.inner ℝ hy
  rw [inner_zero_right,zero_add,hd] at hh
  convert! (((((hh.pow 2).const_mul 3).div (hn.pow 5) (pow_ne_zero _ hx.ne')).sub
    ((hasDerivAt_const τ (1:ℝ)).div (hn.pow 3) (pow_ne_zero _ hx.ne'))).const_mul (M.G*M.m₁)) using 1
  simp only [tideRate,hd]
  norm_num

  field_simp
  left
  rw [hd]
  ring

theorem Sight.tide_slope (j : Sight M e D f τ d) :
    Tendsto (fun t => (tidal M f t-tide M (jacobi M f τ) d)/(t-τ)) (𝓝[≠] τ)
      (𝓝 (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d)) := by
  have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt
  have hs := tide_rate_formula M j.radius_pos (direction_here f τ d) hx j.direction_rate
  apply hs.tendsto_slope.congr'
  filter_upwards [j.arc.gap,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hx.continuousAt.norm.eventually (lt_mem_nhds j.radius_pos))] with t ht hu hr
  rw [slope_def_field]
  change 0 < ‖jacobi M f t‖ at hr
  rw [tidal,tide_eq hr (ray_norm ht),tide_eq j.radius_pos j.unit,direction_here,direction,
    ite_eq_right (show t≠τ from hu)]
  have h₀ := j.radius_pos
  have h₁ := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp

theorem Sight.tide_small (j : Sight M e D f τ d) :
    Tendsto (fun t => (tidal M f t-tide M (jacobi M f τ) d)/lengthAt f t)
      (𝓝[≠] τ) (𝓝 0) := by
  have h := j.tide_slope.mul j.arc.first_small
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_mul_div_cancel₀ (sub_ne_zero.mpr (show t≠τ from ht))

end Impact

end Tidal.LongRange

end ThreeBody.Space
