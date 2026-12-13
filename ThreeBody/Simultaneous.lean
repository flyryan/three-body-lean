module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Solving the simultaneous matching equations on arbitrary index sets

A uniform contraction in the maximum distance makes sense on an
infinite list even though the ordinary function space topology is
pointwise. We use a uniform estimate on all iterates and take their
limits one coordinate at a time. No truncation or periodic approximation
of a two-sided address is needed.
-/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ThreeBody.Matching

variable {I X : Type*} [MetricSpace X]

structure Uniform (F : (I → X) → I → X) (q D : ℝ) : Prop where
  nonneg : 0 ≤ q
  small : q < 1
  length : 0 ≤ D
  size : ∀ x y : X, dist x y ≤ D
  step : ∀ u v : I → X, ∀ r : ℝ, 0 ≤ r → (∀ i, dist (u i) (v i) ≤ r) →
    ∀ i, dist (F u i) (F v i) ≤ q * r

namespace Uniform
variable {F : (I → X) → I → X} {q D : ℝ} (H : Uniform F q D)
include H

theorem decay (n : ℕ) (u v : I → X) (i : I) :
    dist (F^[n] u i) (F^[n] v i) ≤ D * q^n := by
  induction n generalizing i with
  | zero => simpa using H.size (u i) (v i)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      pow_succ,← mul_assoc,mul_comm _ q]
    exact H.step _ _ _ (mul_nonneg H.length (pow_nonneg H.nonneg _)) ih i

theorem limit : Tendsto (fun n : ℕ => D * q^n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one H.nonneg H.small).const_mul D

theorem cauchy (u : I → X) (i : I) : CauchySeq (fun n : ℕ => F^[n] u i) := by
  apply cauchySeq_of_le_geometric q D H.small
  intro n
  exact H.decay n u (F u) i

theorem at_limit {u z : I → X}
    (hz : ∀ i, Tendsto (fun n : ℕ => F^[n] u i) atTop (𝓝 (z i)))
    (n : ℕ) (i : I) : dist (F^[n] u i) (z i) ≤ D * q^n := by
  apply le_of_tendsto (tendsto_const_nhds.dist ((hz i).comp (tendsto_add_atTop_nat n)))
  filter_upwards with m
  change dist (F^[n] u i) (F^[m+n] u i) ≤ _
  rw [Nat.add_comm m,Function.iterate_add_apply]
  exact H.decay n _ _ _

theorem unique {u v : I → X} (hu : F u = u) (hv : F v = v) : u = v := by
  funext i
  have h : dist (u i) (v i) ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds H.limit
    filter_upwards with n
    simpa only [Function.iterate_fixed hu,Function.iterate_fixed hv] using H.decay n u v i
  exact dist_le_zero.mp h

/-- The domain may be a product of closed balls and the index set may be
all integers. Both diameter and contraction factor are independent of
the number of equations. -/
theorem solve [CompleteSpace X] [Nonempty X] : ∃! z, F z = z := by
  let u : I → X := fun _ => Classical.arbitrary X
  choose z hz using fun i => cauchySeq_tendsto_of_complete (H.cauchy u i)
  have eq : F z = z := by
    funext i
    have hh : Tendsto (fun n : ℕ => F^[n+1] u i) atTop (𝓝 (F z i)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have vanishes : Tendsto (fun n : ℕ => q * (D * q^n)) atTop (𝓝 0) := by
        simpa using H.limit.const_mul q
      apply squeeze_zero (fun _ => dist_nonneg) _ vanishes
      intro n
      rw [Function.iterate_succ_apply']
      exact H.step _ _ _ (mul_nonneg H.length (pow_nonneg H.nonneg _)) (H.at_limit hz n) i
    exact tendsto_nhds_unique hh ((hz i).comp (tendsto_add_atTop_nat 1))
  exact ⟨z,eq,fun _ h => H.unique h eq⟩

theorem error {z : I → X} (hz : F z = z) (n : ℕ) (u : I → X) (i : I) :
    dist (F^[n] u i) (z i) ≤ D * q^n := by
  simpa only [Function.iterate_fixed hz] using H.decay n u z i

end Uniform
end ThreeBody.Matching
