module

public import ThreeBody.SpaceFlyoutCoulombImpactSixteen

/-! # Scaled differences between two actual collision histories -/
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
/-- A scaled difference in the signed collision chart. -/
def Diff (τ : ℝ) (n : ℕ) (p q : ℝ → ℝ) (a : ℝ) :=
  Lead n (fun u => p (τ+u^3)-q (τ+u^3)) a

lemma toDiff (hp : Tendsto (fun t => (p t-q t)/(t-τ)^n) (𝓝[≠] τ) (𝓝 a)) :
    Diff τ (3*n) p q a := by
  apply (hp.comp (cube_punctured τ)).congr'
  filter_upwards with u
  rw [Function.comp_apply,add_sub_cancel_left,pow_mul]

lemma toDiff0 (hp : Tendsto p (𝓝[≠] τ) (𝓝 a)) (hq : Tendsto q (𝓝[≠] τ) (𝓝 b)) :
    Diff τ 0 p q (a-b) := by
  simpa only [Diff,Lead,pow_zero,div_one,Function.comp_def] using
    (hp.sub hq).comp (cube_punctured τ)

lemma toDiff1 (hp : Tendsto (fun t => (p t-q t)/(t-τ)) (𝓝[≠] τ) (𝓝 a)) :
    Diff τ 3 p q a := toDiff (n:=1) (by simpa using hp)

namespace Diff
variable {m : ℕ}

lemma lower (h : Diff τ n p q a) (hm : m<n) : Diff τ m p q 0 :=
  Lead.lower h hm

lemma uniq (h : Diff τ n p q a) (k : Diff τ n p q b) : a=b :=
  Lead.unique h k

lemma zero (h : Diff τ n p q 0) (hm : m≤n) : Diff τ m p q 0 :=
  Lead.zero h hm

lemma plus (h : Diff τ n p q a) (k : Diff τ n p₁ q₁ b) : Diff τ n
    (fun t => p t+p₁ t) (fun t => q t+q₁ t) (a+b) := by
  apply (Lead.add h k).congr
  filter_upwards with u
  ring

lemma minus (h : Diff τ n p q a) (k : Diff τ n p₁ q₁ b) : Diff τ n
    (fun t => p t-p₁ t) (fun t => q t-q₁ t) (a-b) := by
  apply (Lead.sub h k).congr
  filter_upwards with u
  ring

lemma scale (h : Diff τ n p q a) (b : ℝ) :
    Diff τ n (fun t => b*p t) (fun t => b*q t) (b*a) := by
  apply (Lead.factor (c:=b) h).congr
  filter_upwards with u
  rw [mul_sub]

lemma eq (h : Diff τ n p q a) (hp : p =ᶠ[𝓝[≠] τ] p₁) (hq : q =ᶠ[𝓝[≠] τ] q₁) :
    Diff τ n p₁ q₁ a := by
  apply Lead.congr h
  filter_upwards [(cube_punctured τ).eventually hp,(cube_punctured τ).eventually hq]
    with u hu hv
  rw [hu,hv]

lemma mul {i k j : ℕ} (h : Diff τ n p q a) (h' : Diff τ m p₁ q₁ b)
    (hp : Lead i (chart p τ) r) (hq : Lead k (chart q₁ τ) c)
    (he : n+k=j) (he' : i+m=j) :
    Diff τ j (fun t => p t*p₁ t) (fun t => q t*q₁ t) (a*c+r*b) := by
  have hh := hp.prod h'
  have ht := Lead.prod h hq
  rw [he'] at hh
  rw [he] at ht
  apply (ht.add hh).congr
  filter_upwards with u
  simp only [chart]
  ring

end Diff

end Impact

end Tidal.LongRange

end ThreeBody.Space
