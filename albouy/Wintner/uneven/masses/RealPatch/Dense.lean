module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Algebra.MvPolynomial.Cardinal

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

open MvPolynomial

variable {ι : Type} [Finite ι]

omit [Finite ι] in
lemma continuous_values (p : MvPolynomial ι ℚ) :
    Continuous fun x : ι → ℝ => aeval x p := by
  have t:=continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) p)
  simp only [eval_map] at t
  exact t

lemma dense_ne_zero (p : MvPolynomial ι ℚ) (hp : p≠0) :
    Dense {x : ι → ℝ | aeval x p ≠ 0} := by
  classical
  let := Fintype.ofFinite ι
  rw [dense_iff_inter_open]
  rintro U hU ⟨x,hx⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  rw [ball_pi x hr] at h
  by_contra n
  apply hp
  apply MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective
  rw [map_zero]
  refine MvPolynomial.funext_set (fun i=>Metric.ball (x i) r)
    (fun i=>infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)) ?_
  intro y hy
  rw [eval_map,map_zero]
  exact Classical.byContradiction fun b=>n ⟨y,h hy,b⟩

/-- Arbitrarily small perturbations suffice for algebraic independence. -/
theorem independent : Dense {x : ι → ℝ | AlgebraicIndependent ℚ x} := by
  classical
  let := Fintype.ofFinite ι
  let : Countable (MvPolynomial ι ℚ) :=
    Cardinal.mk_le_aleph0_iff.mp (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  let f (p : {p : MvPolynomial ι ℚ // p≠0}) := {x : ι → ℝ | aeval x p.val ≠ 0}
  have d : Dense (⋂ p, f p) := dense_iInter_of_isOpen
    (fun p=>isOpen_ne_fun (continuous_values p.val) continuous_const)
    (fun p=>dense_ne_zero p.val p.property)
  refine d.mono ?_
  intro x hx
  exact algebraicIndependent_iff.mpr fun p h=>by
    by_contra he
    exact mem_iInter.mp hx ⟨p,he⟩ h

end RealPatch
