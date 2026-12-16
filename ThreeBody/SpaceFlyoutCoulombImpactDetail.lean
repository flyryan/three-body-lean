module

public import ThreeBody.SpaceFlyoutCoulombImpactCubic

/-! # A local scalar measurement of the squared inner energy and exterior binding rate -/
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
lemma read_detail (hm : 0 < μ) (h₀ : Features τ η β p)
    (he : Expansion τ ρ (fun t => centered τ η β p t * ρ t / μ^2) 0 b (3*(γ/μ)))
    (hj : Tendsto (fun t => ρ t*(p t-β)) (𝓝[≠] τ) (𝓝 μ)) :
    Detail τ η β (b*μ^2) γ p := by
  refine ⟨h₀,(he.middle.mul_const (μ^2)).congr' ?_,?_⟩
  · filter_upwards [he.scales.gap] with t hr
    rw [sub_zero]
    field_simp
  have hx := (he.last.mul_const (μ^2)).div (hj.const_mul 3) (by positivity)
  rw [show 3*(γ/μ)*μ^2/(3*μ)=γ by field_simp] at hx
  apply hx.congr'
  filter_upwards [he.scales.gap,hj.eventually (lt_mem_nhds hm),eventually_mem_nhdsWithin]
    with t hr hp hu
  have hd := sub_ne_zero.mpr (show t≠τ from hu)
  have hp' := pos_of_mul_pos_right hp hr.le
  simp only [Pi.div_apply,sub_zero]
  field_simp

theorem Arc.detail (j : Arc κ α τ ρ ν ψ) (hm : 0 < μ)
    (hf : Tendsto (fun t => (ψ t-α)/(t-τ)) (𝓝[≠] τ) (𝓝 0))
    (hd : Tendsto (fun t => (q t-a)/(t-τ)) (𝓝[≠] τ) (𝓝 γ))
    (hp : p =ᶠ[𝓝[≠] τ] fun t => μ/ρ t+q t) :
    Detail τ (firstCoeff κ μ) (a-μ*α/(10*κ)) (30/7*(α/(10*κ))^2*μ^2) γ p := by
  have hk := j.mu
  let b := α/(10*κ)
  have he : α=10*κ*b := (mul_div_cancel₀ α (by positivity : 10*κ ≠ 0)).symm
  have hv : Expansion τ ρ q a 0 γ := ⟨j.scales,by simpa only [zero_mul,sub_zero] using hd⟩
  have hx : Expansion τ ρ (fun t => b+(q t-a)/μ) b 0 (γ/μ) := by
    refine ⟨j.scales,(hd.div_const μ).congr' <| Eventually.of_forall fun t => ?_⟩
    ring
  have ho : a-μ*α/(10*κ)=a-μ*b := by dsimp [b]; ring
  apply read_detail hm ((j.finite_part hm hv.value).convert hp.symm)
  · apply (cubic_multiplication (j.normalized_clock hf he) hx).eq
    filter_upwards [j.gap,hp] with t hr hu
    exact centered_algebra hr hm ho hu
  have hz := (j.length.mul (hv.value.sub_const (a-μ*α/(10*κ)))).const_add μ
  rw [zero_mul,add_zero] at hz
  apply hz.congr'
  filter_upwards [j.gap,hp] with t ht hu
  rw [hu]
  field_simp
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
