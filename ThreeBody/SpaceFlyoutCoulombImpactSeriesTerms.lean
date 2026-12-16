module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoSixteen

/-! # Taylor coefficients and products at the contact clock -/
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
/-- Ordinary Taylor coefficient in the signed cube root of physical time. -/
def term (p : ℝ → ℝ) (n : ℕ) := iteratedDeriv n p 0 / (n.factorial:ℝ)

def convolution (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), a i*b (n-i)

lemma term_eq (he : p =ᶠ[𝓝 0] q) (n : ℕ) : term p n = term q n := by
  rw [term,term,he.iteratedDeriv_eq n]

lemma term_eq_punctured (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0)
    (he : p =ᶠ[𝓝[≠] 0] q) (n : ℕ) : term p n = term q n := by
  apply term_eq
  have he' : p 0=q 0 := tendsto_nhds_unique
    ((hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  change ∀ᶠ t in 𝓝[≠] (0:ℝ), p t=q t at he
  rw [eventually_nhdsWithin_iff] at he
  filter_upwards [he] with u hu
  by_cases h : u=0
  · exact h.symm ▸ he'
  exact hu h

lemma term_zero (p : ℝ → ℝ) : term p 0=p 0 := by simp [term]

lemma term_const (a : ℝ) (n : ℕ) :
    term (fun _ => a) n = if n=0 then a else 0 := by
  by_cases h : n=0
  · simp [h,term_zero]
  simp [term,iteratedDeriv_const,h]

lemma term_add (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) (n : ℕ) :
    term (fun u => p u + q u) n = term p n + term q n := by
  rw [term,term,term,iteratedDeriv_fun_add hp.contDiffAt hq.contDiffAt,add_div]

lemma term_sub (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) (n : ℕ) :
    term (fun u => p u - q u) n = term p n - term q n := by
  rw [term,term,term,iteratedDeriv_fun_sub hp.contDiffAt hq.contDiffAt,sub_div]

lemma term_scale (a : ℝ) (hp : AnalyticAt ℝ p 0) (n : ℕ) :
    term (fun u => a * p u) n = a * term p n := by
  rw [term,term,iteratedDeriv_const_mul _ hp.contDiffAt,mul_div_assoc]

lemma term_mul (hp : AnalyticAt ℝ p 0) (hq : AnalyticAt ℝ q 0) (n : ℕ) :
    term (fun u => p u * q u) n = convolution (term p) (term q) n := by
  rw [term,iteratedDeriv_fun_mul hp.contDiffAt hq.contDiffAt,Finset.sum_div,convolution]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h₀ : 0 < (n.factorial : ℝ) := by positivity
  have h₁ : 0 < (i.factorial : ℝ) := by positivity
  have h₂ : 0 < ((n-i).factorial : ℝ) := by positivity
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),term,term]
  field_simp

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
