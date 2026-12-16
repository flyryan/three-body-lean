module

public import ThreeBody.SpaceFlyoutCoulombImpactJetPulse

/-! # One normalized polynomial for the first nine readings -/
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
namespace Compare
variable {A B : Imprint} {r₁ r₂ v₁ v₂ : ℝ}
/-- Remove the physical constant and linear terms from the scaled acceleration. -/
def signal (A : Imprint) (p : ℝ → ℝ) (s u : ℝ) :=
  sample p s u - A.finite*u^2 - A.odd*u^5

def residual (A : Imprint) (r u x : ℝ) :=
  (((x^3/A.residue-1)*x^2-A.even*u^4)*x-A.stretch*u^6)*x-r*u^8

def normalized (A : Imprint) (r : ℝ) (p : ℝ → ℝ) (s u : ℝ) :=
  residual A r u (signal A p s u)

lemma signal_limit (A : Imprint) (hp : Tendsto (sample p s) (𝓝[≠] 0) (𝓝 a)) :
    Tendsto (signal A p s) (𝓝[≠] 0) (𝓝 a) := by
  have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [signal,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 5 ≠ 0),mul_zero,sub_zero]
    using! (hp.sub ((hu.pow 2).const_mul A.finite)).sub ((hu.pow 5).const_mul A.odd)

lemma signal_eq (A : Imprint) (p : ℝ → ℝ) (s u : ℝ) :
    signal A p s u=u^2*(sensor p (s+u^3)-A.odd*(s+u^3-s)-A.finite) := by
  rw [signal,sample]
  ring

lemma normalized_identity (A : Imprint) (r : ℝ) (p : ℝ → ℝ) (s u : ℝ) :
    normalized A r p s u = u^8*(
      sixth s A.residue A.finite A.even A.odd A.stretch (sensor p) (s+u^3) - r) := by
  simp only [normalized,residual,signal_eq,sixth,add_sub_cancel_left]
  generalize sensor p (s+u^3)-A.odd*u^3-A.finite=x
  ring

lemma residual_limit (h : Inclination A r v p s) (ha : a≠0)
    (hp : Tendsto (sample p s) (𝓝[≠] 0) (𝓝 a)) :
    Lead 9 (normalized A r p s) (v*a) := by
  have hv := (h.2.2.slope.comp (cube_punctured s)).mul (signal_limit A hp)
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin,(signal_limit A hp).eventually_ne ha] with u hu hs
  have hn : u≠0 := hu
  rw [signal_eq] at hs
  have hm := right_ne_zero_of_mul hs
  simp only [Function.comp_apply,seventh,normalized_identity,signal_eq,add_sub_cancel_left] at hm ⊢
  rw [mul_comm A.odd] at hm
  field_simp

end Compare

end Impact

end Tidal.LongRange

end ThreeBody.Space
