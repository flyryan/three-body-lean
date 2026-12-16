module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesFactors

/-! # Resolving the free coefficient at the second inner order -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l
lemma pair_length (u : ℝ) : lengthAt f (τ+u^3)=ℓ*u^2*‖X u‖ := by
  change ‖pair _‖=_
  rw [l.inner,norm_smul,Real.norm_of_nonneg (mul_nonneg l.positive.le (sq_nonneg _))]

lemma unit_limit :
    Tendsto (fun u => ‖X u‖) (𝓝[≠] 0) (𝓝 1) := by
  simpa only [l.x₀,l.unit] using
    (l.ax.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))

lemma inner_cube :
    Lead 2 (fun u => ‖X u‖^3-1) (27*instant M e f τ/(10*ℓ^2)) := by
  have hh := (l.arc.clock_slope.comp (cube_punctured τ)).mul
    ((l.unit_limit.pow 4).const_mul (-ℓ^4))
  have hp := gm_pos M
  have hl := l.positive
  have hk : gm M=2*ℓ^3/9 := by linarith only [l.leading]
  rw [hk,show -(2*instant M e f τ)/(15*(2*ℓ^3/9)^2)*(-ℓ^4*1^4) =
    27*instant M e f τ/(10*ℓ^2) by field_simp; ring] at hh
  apply hh.congr'
  filter_upwards [l.unit_limit.eventually (lt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with u hu hn
  have hu' : 0 < ‖X u‖ := hu
  have hu'' : u≠0 := hn
  simp only [Function.comp_apply,l.pair_length,add_sub_cancel_left]
  field_simp
  ring

lemma inner_radius :
    Lead 2 (fun u => ⟪X u,X u⟫-1) (9*instant M e f τ/(5*ℓ^2)) := by
  have hw := l.unit_limit
  have hh := Tendsto.mul l.inner_cube
    ((hw.add_const 1).div (((hw.pow 2).add hw).add_const 1) (by norm_num))
  rw [show 27*instant M e f τ/(10*ℓ^2)*((1+1)/(1^2+1+1))=9*instant M e f τ/(5*ℓ^2) by ring] at hh
  apply hh.congr'
  filter_upwards with u
  have he : 0 < ‖X u‖^2+‖X u‖+1 := by positivity
  simp only [real_inner_self_eq_norm_sq,Pi.div_apply,div_mul_eq_mul_div]
  congr 1
  field_simp
  ring

lemma inner_second :
    term (fun u => ⟪X u,X u⟫) 2=9*instant M e f τ/(5*ℓ^2) := by
  have hx : AnalyticAt ℝ (fun u => ⟪X u,X u⟫) 0 :=
    (l.ax.contDiffAt.inner ℝ l.ax.contDiffAt).analyticAt
  exact term_increment hx (by decide) l.inner_radius
lemma limit_speed :
    Tendsto (fun u => (u^3)⁻¹ • euler Y u) (𝓝[≠] 0)
      (𝓝 ((3/R) • deriv (jacobi M f) τ)) := by
  have hv := (Ejection.spectator_law l.flight l.here l.separate).continuousAt.tendsto
  have ht : Tendsto (fun u : ℝ => τ+u^3) (𝓝[≠] 0) (𝓝 τ) :=
    (cube_punctured τ).mono_right nhdsWithin_le_nhds
  apply ((hv.comp ht).const_smul (3/R)).congr'
  filter_upwards [l.far_equation,self_mem_nhdsWithin] with u hu hn
  have hn' : u≠0 := hn
  have hr := l.distant
  apply smul_right_injective E hr.ne'
  change R • (3/R) • deriv (jacobi M f) (τ+u^3) = R • (u^3)⁻¹ • euler Y u
  rw [smul_comm R ((u^3)⁻¹),hu.1,smul_smul,smul_smul]
  field_simp

lemma third (hz : AnalyticAt ℝ Z 0) :
    term (fun u => ⟪Z u,euler Y u⟫) 3 = (3/R)*⟪Z 0,deriv (jacobi M f) τ⟫ := by
  have hh : AnalyticAt ℝ (fun u => ⟪Z u,euler Y u⟫) 0 :=
    (hz.contDiffAt.inner ℝ (euler_analytic l.ay).contDiffAt).analyticAt
  apply term_lead hh
  have hv := (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).inner
    (𝕜:=ℝ) l.limit_speed
  simpa only [Lead,real_inner_smul_right,div_eq_inv_mul] using hv

lemma sixth :
    term (fun u => ⟪euler Y u,euler Y u⟫) 6=(3/R)^2*‖deriv (jacobi M f) τ‖^2 := by
  have hv := euler_analytic l.ay
  have hh : AnalyticAt ℝ (fun u => ⟪euler Y u,euler Y u⟫) 0 :=
    (hv.contDiffAt.inner ℝ hv.contDiffAt).analyticAt
  apply term_lead hh
  have hm := l.limit_speed.inner (𝕜:=ℝ) l.limit_speed
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    ←mul_assoc,←sq] at hm
  apply hm.congr'
  filter_upwards with u
  rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,←inv_pow,←pow_mul,
    div_eq_inv_mul,inv_pow]

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
