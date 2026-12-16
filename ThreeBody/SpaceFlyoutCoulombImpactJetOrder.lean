module

public import ThreeBody.SpaceFlyoutCoulombImpactPhysicalChart
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The finite record in a cubic clock -/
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
/-- Derivative orders 0 through n of observations in their own signed
cube-root clocks. The two clock centers may be different. -/
def Jet (n : ℕ) (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ i ≤ n, iteratedDeriv i (chart p s) 0 = iteratedDeriv i (chart q t) 0

def Flat (n : ℕ) (p : ℝ → ℝ) : Prop :=
  ∀ i ≤ n, iteratedDeriv i p 0=0

lemma jet_flat (hp : AnalyticAt ℝ (chart p s) 0) (hq : AnalyticAt ℝ (chart q t) 0) :
    Jet n p s q t ↔ Flat n (chart p s-chart q t) := by
  unfold Jet Flat
  apply forall_congr'
  intro i
  rw [iteratedDeriv_sub hp.contDiffAt hq.contDiffAt,sub_eq_zero]

lemma Jet.mono {m : ℕ} (h : Jet n p s q t) (hm : m ≤ n) : Jet m p s q t :=
  fun i hi => h i (hi.trans hm)

lemma Jet.size (h : Jet n p s q t) : p s=q t := by
  simpa only [iteratedDeriv_zero,chart,zero_pow (by decide : 3≠0),add_zero] using h 0 (Nat.zero_le n)

lemma Flat.next (h : Flat (n+1) p) : Flat n (deriv p) := by
  intro i hi
  rw [←iteratedDeriv_succ']
  exact h _ (Nat.succ_le_succ hi)

lemma jet_limit (ha : AnalyticAt ℝ p 0) (h : ∀ i < n, iteratedDeriv i p 0=0) :
    Tendsto (fun u : ℝ => p u/u^n) (𝓝[≠] 0) (𝓝 (iteratedDeriv n p 0/n.factorial)) := by
  induction n generalizing p with
  | zero =>
    simpa using (ha.continuousAt.continuousWithinAt (s:={(0:ℝ)}ᶜ)).tendsto
  | succ n ih =>
    have h₀ : p 0=0 := by simpa using h 0 (Nat.zero_lt_succ n)
    have hd : ∀ᶠ u in 𝓝[≠] (0:ℝ), HasDerivAt p (deriv p u) u := by
      filter_upwards [ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u hu
      exact hu.hasStrictDerivAt.hasDerivAt
    have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hm (u : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*u^n) u := by
      simpa using hasDerivAt_pow (n+1) u
    apply HasDerivAt.lhopital_zero_nhdsNE hd (Eventually.of_forall hm)
    · filter_upwards [self_mem_nhdsWithin] with u hne
      exact mul_ne_zero (by positivity) (pow_ne_zero _ (show u≠0 from hne))
    · simpa only [h₀] using (ha.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
    · simpa using hu.pow (n+1)
    have hl := ih ha.deriv (fun i hi => by rw [←iteratedDeriv_succ']; exact h _ (by omega))
    rw [iteratedDeriv_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    convert! hl.div_const (n+1:ℝ) using 2
    all_goals
      simp only [div_eq_mul_inv,mul_inv]
      ring

lemma Flat.little (h : Flat n p) (ha : AnalyticAt ℝ p 0) :
    Tendsto (fun u : ℝ => p u/u^n) (𝓝[≠] 0) (𝓝 0) := by
  have hl := jet_limit (n:=n) ha (fun i hi => h i hi.le)
  rwa [h n le_rfl,zero_div] at hl

lemma flat_of_little (ha : AnalyticAt ℝ p 0)
    (h : Tendsto (fun u : ℝ => p u/u^n) (𝓝[≠] 0) (𝓝 0)) : Flat n p := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hl := h.mul (hu.pow (n-i))
    rw [zero_mul] at hl
    have hn := jet_limit (n:=i) ha fun j hj => ih j hj (hj.le.trans hi)
    have hh : iteratedDeriv i p 0/i.factorial=0 := by
      refine tendsto_nhds_unique hn (hl.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht₀ : t≠0 := ht
      rw [div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero _ ht₀) (pow_ne_zero _ ht₀)]
      rw [mul_assoc,←pow_add,show n-i+i=n by omega]
    exact (div_eq_zero_iff.mp hh).resolve_right (by positivity)

end Impact

end Tidal.LongRange

end ThreeBody.Space
