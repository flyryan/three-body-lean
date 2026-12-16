module

public import ThreeBody.SpaceFlyoutCoulombImpactChartRecord

/-! # Leading coefficients and integration in the signed clock -/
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
/-- Leading coefficient at order n. Lower orders must vanish. -/
def Lead (n : ℕ) (p : ℝ → ℝ) (a : ℝ) :=
  Tendsto (fun u => p u/u^n) (𝓝[≠] 0) (𝓝 a)

namespace Lead
variable {m : ℕ}

lemma unique (h : Lead n p a) (k : Lead n p b) : a=b := tendsto_nhds_unique h k

lemma congr (h : Lead n p a) (he : p =ᶠ[𝓝[≠] 0] q) : Lead n q a :=
  Tendsto.congr' (he.mono fun x v => congrArg (fun u => u / x^n) v) h

lemma lower (h : Lead n p a) (hm : m<n) : Lead m p 0 := by
  have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := Tendsto.mul h (hu.pow (n-m))
  rw [zero_pow (show n-m≠0 by omega),mul_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu'
  have hn : u≠0 := hu'
  rw [div_mul_eq_mul_div,div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)]
  rw [mul_assoc,←pow_add,show n-m+m=n by omega]

lemma limit (h : Lead n p a) (hn : 0<n) : Tendsto p (𝓝[≠] 0) (𝓝 0) := by
  simpa only [Lead,pow_zero,div_one] using h.lower hn

lemma zero (h : Lead n p 0) (hm : m≤n) : Lead m p 0 :=
  hm.eq_or_lt.elim (fun e => e.symm ▸ h) h.lower

lemma add (h : Lead n p a) (k : Lead n q b) : Lead n (fun u => p u+q u) (a+b) := by
  simpa only [Lead,add_div] using Tendsto.add h k

lemma sub (h : Lead n p a) (k : Lead n q b) : Lead n (fun u => p u-q u) (a-b) := by
  simpa only [Lead,sub_div] using Tendsto.sub h k

lemma prod (h : Lead n p a) (k : Lead m q b) : Lead (n+m) (fun u => p u*q u) (a*b) := by
  simpa only [Lead,pow_add,div_mul_div_comm] using Tendsto.mul h k

lemma weight (h : Lead n p a) (k : Tendsto q (𝓝[≠] 0) (𝓝 b)) :
    Lead n (fun u => p u*q u) (a*b) := by
  simpa only [Lead,div_mul_eq_mul_div] using Tendsto.mul h k

lemma divided (h : Lead n p a) (k : Tendsto q (𝓝[≠] 0) (𝓝 b)) (hb : b≠0) :
    Lead n (fun u => p u/q u) (a/b) := by
  apply (Tendsto.div h k hb).congr'
  filter_upwards with u
  simp only [Pi.div_apply,div_right_comm (p u) (q u)]

lemma factor {c : ℝ} (h : Lead n p a) : Lead n (fun u => c*p u) (c*a) := by
  simpa only [Lead,mul_div_assoc] using Tendsto.const_mul c h

lemma integrate (h : Lead n q a) (hp : Tendsto p (𝓝[≠] 0) (𝓝 0))
    (hd : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt p (q t) t) :
    Lead (n+1) p (a/(n+1)) := by
  have hu : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hm (u : ℝ) : HasDerivAt (fun t : ℝ => t^(n+1)) ((n+1:ℝ)*u^n) u := by
    simpa using hasDerivAt_pow (n+1) u
  apply HasDerivAt.lhopital_zero_nhdsNE hd (Eventually.of_forall hm) _ hp
  · simpa using hu.pow (n+1)
  · apply (Tendsto.div_const h (n+1:ℝ)).congr'
    filter_upwards with u
    simp only [div_eq_mul_inv,mul_inv]
    ring
  filter_upwards [self_mem_nhdsWithin] with u hne
  exact mul_ne_zero (by positivity) (pow_ne_zero _ (show u≠0 from hne))

end Lead

end Impact

end Tidal.LongRange

end ThreeBody.Space
