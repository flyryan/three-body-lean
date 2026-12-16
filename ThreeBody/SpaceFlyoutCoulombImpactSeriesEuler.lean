module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesTerms

/-! # Euler differentiation and time shifts in a contact chart -/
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
/-- Multiplication by a power of the chart variable at coefficient level. -/
def offset (k : ℕ) (p : ℕ → ℝ) (n : ℕ) := if k ≤ n then p (n-k) else 0

def dilate (p : ℝ → ℝ) (z : ℝ) := z*deriv p z

lemma term_shift_one (hp : AnalyticAt ℝ p 0) (n : ℕ) :
    term (fun u => u*p u) (n+1)=term p n := by
  change term (fun u => id u * p u) (n+1) = _
  rw [term_mul analyticAt_id hp,convolution,
    Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp [term,iteratedDeriv_id]
  intro i _ hi
  simp [term,iteratedDeriv_id,hi]

lemma term_shift (k : ℕ) (hp : AnalyticAt ℝ p 0) (n : ℕ) :
    term (fun u => u^k*p u) n=offset k (term p) n := by
  induction k generalizing n with
  | zero => simp [offset]
  | succ k ih =>
    cases n with
    | zero => simp [offset,term_zero]
    | succ n =>
      have ha : AnalyticAt ℝ (fun u => u^k*p u) 0 := (analyticAt_id.pow k).mul hp
      rw [show (fun u => u^(k+1)*p u)=(fun u => u*(u^k*p u)) by
        funext u; rw [pow_succ',mul_assoc],term_shift_one ha,ih]
      simp [offset]

lemma term_dilate (hp : AnalyticAt ℝ p 0) (n : ℕ) :
    term (dilate p) n = n*term p n := by
  cases n with
  | zero => simp [term_zero,dilate]
  | succ n =>
    unfold dilate
    rw [term_shift_one hp.deriv,term,term,iteratedDeriv_succ',
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    have h₀ : 0 < (n.factorial : ℝ) := by positivity
    field_simp

lemma term_lead (hp : AnalyticAt ℝ p 0) (hl : Lead n p a) : term p n=a := by
  induction n using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    refine tendsto_nhds_unique (jet_limit hp ?_) hl
    intro i hi
    have h₀ : 0 < (i.factorial : ℝ) := by positivity
    have hh := ih i hi (hl.lower hi)
    exact (div_eq_zero_iff.mp hh).resolve_right h₀.ne'

lemma term_increment (hp : AnalyticAt ℝ p 0) (hn : 0<n)
    (hl : Lead n (fun u => p u-b) a) : term p n=a := by
  have hq := term_lead (hp.fun_sub analyticAt_const) hl
  rwa [term_sub hp analyticAt_const,term_const,ite_eq_right hn.ne',sub_zero] at hq

lemma term_jet (p q : ℝ → ℝ) (s t : ℝ) (n : ℕ) :
    Jet n p s q t ↔ ∀ k≤n, term (chart p s) k=term (chart q t) k := by
  unfold Jet term
  apply forall_congr'
  intro k
  have h : 0 < (k.factorial : ℝ) := by positivity
  rw [div_left_inj₀ h.ne']

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
