module

public import ThreeBody.SpaceFlyoutCoulombImpactDiff

/-! # Integration and powers in the signed clock -/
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

namespace Diff

lemma integral (h : Diff τ n p q a)
    (hp : ∀ᶠ v in 𝓝[≠] τ, HasDerivAt p₁ (p v) v)
    (hq : ∀ᶠ v in 𝓝[≠] τ, HasDerivAt q₁ (q v) v)
    (hz : Diff τ 0 p₁ q₁ 0) : Diff τ (n+3) p₁ q₁ (3*a/(n+3)) := by
  have hb : Lead 2 (fun u => u^2) 1 := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (div_self (pow_ne_zero _ (show u≠0 from hu))).symm
  have ha := (Lead.prod h hb).factor (c:=3)
  have hd : ∀ᶠ u in 𝓝[≠] (0:ℝ), HasDerivAt
      (fun u => p₁ (τ+u^3)-q₁ (τ+u^3)) (3*((p (τ+u^3)-q (τ+u^3))*u^2)) u := by
    filter_upwards [(cube_punctured τ).eventually hp,(cube_punctured τ).eventually hq]
      with u h₁ h₂
    convert! ((h₁.fun_sub h₂).comp u (cube_diff τ u)) using 1
    ring
  have hz' : Tendsto (fun u => p₁ (τ+u^3)-q₁ (τ+u^3)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Diff,Lead,pow_zero,div_one] using hz
  unfold Diff
  convert! ha.integrate hz' hd using 1
  push_cast
  rw [mul_one,show (n:ℝ)+2+1=n+3 by ring]

lemma reciprocal (h : Diff τ n p q a)
    (hp : Tendsto p (𝓝[≠] τ) (𝓝 b)) (hq : Tendsto q (𝓝[≠] τ) (𝓝 c))
    (hb : b≠0) (hc : c≠0) : Diff τ n (fun t => 1/p t) (fun t => 1/q t) (-a/(b*c)) := by
  have H := (Lead.factor (c:= -1) h).divided ((hp.mul hq).comp (cube_punctured τ))
    (mul_ne_zero hb hc)
  rw [neg_one_mul] at H
  apply H.congr
  filter_upwards [(cube_punctured τ).eventually (hp.eventually_ne hb),
    (cube_punctured τ).eventually (hq.eventually_ne hc)] with u hu hv
  rw [Function.comp_apply]
  field_simp
  ring

end Diff

lemma Lead.power (h : Lead n p a) (m : ℕ) :
    Lead (n*m) (fun u => p u ^ m) (a^m) := by
  simpa only [Lead,pow_mul,div_pow] using Tendsto.pow h m

lemma Diff.power {m : ℕ} (h : Diff τ n p q 0) (hp : Lead m (chart p τ) a)
    (hq : Lead m (chart q τ) b) (j : ℕ) :
    Diff τ (n+m*j) (fun t => p t^(j+1)) (fun t => q t^(j+1)) 0 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have H := ih.mul (j:=n+m*(j+1)) h (hp.power (j+1)) hq
      (by rw [Nat.mul_succ,add_assoc]) (Nat.add_comm _ _)
    simpa only [zero_mul,mul_zero,add_zero,pow_succ] using H

end Impact

end Tidal.LongRange

end ThreeBody.Space
