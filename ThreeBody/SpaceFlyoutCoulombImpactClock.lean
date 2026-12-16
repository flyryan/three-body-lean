module

public import ThreeBody.SpaceFlyoutCoulombImpactArc

/-! # The first finite correction to the two-thirds collision clock -/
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
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j

lemma tick :
    ∀ᶠ t in 𝓝[≠] τ, 3*κ*(t-τ) = ρ t*ν t*(1-clockTerm κ τ ρ ν t*ρ t) := by
  filter_upwards [j.gap,j.moving] with t ht hv
  rw [clockTerm]
  field_simp
  ring

lemma main_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u*ν u-3*κ*(u-τ))
      (ρ t*(massTerm κ ρ ν t+ψ t)) t := by
  filter_upwards [j.dr,j.dw,j.gap,j.mass_identity] with t ht hu hp he
  convert! (ht.mul hu).sub (((hasDerivAt_id' t).sub_const τ).const_mul (3*κ)) using 1
  field_simp
  linarith only [he]

lemma second_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^2*ν u)
      (ρ t*(5*κ+ρ t*(2*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.square_rate,j.dw,j.gap,j.mass_identity] with t ht hu hp he
  convert! ht.mul hu using 1
  field_simp
  linarith only [he]

lemma clock_base : Tendsto (fun t => 5*κ+ρ t*(2*massTerm κ ρ ν t+ψ t))
    (𝓝[≠] τ) (𝓝 (5*κ)) := by
  simpa only [zero_mul,add_zero] using
    (j.length.mul ((j.mass_limit.const_mul 2).add j.regular)).const_add (5*κ)

theorem clock_limit :
    Tendsto (clockTerm κ τ ρ ν) (𝓝[≠] τ) (𝓝 (2*α/(5*κ))) := by
  have hp := mul_pos (by norm_num : (0:ℝ)<5) j.mu
  refine HasDerivAt.lhopital_zero_nhdsNE j.main_rate j.second_rate ?_ ?_ ?_ ?_
  · filter_upwards [j.gap,j.clock_base.eventually (lt_mem_nhds hp)] with t ht he
    exact (mul_pos ht he).ne'
  · simpa using (j.length.mul j.pairing_limit).sub ((nearby τ).const_mul (3*κ))
  · simpa using (j.length.pow 2).mul j.pairing_limit
  rw [two_mul]
  refine ((j.mass_limit.add j.regular).div j.clock_base hp.ne').congr' ?_
  filter_upwards [j.gap] with t ht
  exact (mul_div_mul_left _ _ ht.ne').symm

lemma corrected : Tendsto (fun t => 1-clockTerm κ τ ρ ν t*ρ t) (𝓝[≠] τ) (𝓝 1) := by
  simpa only [mul_zero,sub_zero] using (j.clock_limit.mul j.length).const_sub 1

lemma quotient :
    ∀ᶠ t in 𝓝[≠] τ, (t-τ)^2/ρ t^3 =
      ((2*κ+ρ t*massTerm κ ρ ν t)*(1-clockTerm κ τ ρ ν t*ρ t)^2)/(9*κ^2) := by
  filter_upwards [j.gap,j.tick,j.mass_identity] with t ht hy he
  have hp := j.mu
  have hx := congrArg (fun x => x^2) hy
  simp only [mul_pow,he] at hx
  field_simp
  linarith only [hx]

theorem first_clock :
    Tendsto (fun t => (t-τ)^2/ρ t^3) (𝓝[≠] τ) (𝓝 (2/(9*κ))) := by
  have hk := j.mu
  have hx := ((((j.length.mul j.mass_limit).const_add (2*κ)).mul
    (j.corrected.pow 2)).div_const (9*κ^2))
  rw [show (2*κ+0*α)*1^2/(9*κ^2)=2/(9*κ) by field_simp;ring] at hx
  exact hx.congr' (j.quotient.mono fun _ ht => ht.symm)

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
