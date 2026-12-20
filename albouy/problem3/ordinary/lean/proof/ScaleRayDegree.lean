import ScaleRayList
import Mathlib.RingTheory.MvPolynomial.Basic

/-! From finitely many jet columns to bounded degree, then to arbitrary real polynomials. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled
namespace Path
variable {n : ℕ}
 (R : Path) (m : Data) (p : Snapshot) (c : Fin n → ℝ)


def contrary (k : ℕ) :=
  {s : ℝ | 0 < s ∧ ∃ f : Sampled.Poly n, f.totalDegree ≤ k ∧
    holds m c f (R.launch p s) ∧ ¬Clocks.allValues (R.level p s m) f}

theorem finite_degree (h : m.Valid p) (N : p.2.pair ≠ 0)
    (e : ∀ᶠ x in atTop, R.Exact m p c x) (k : ℕ) :
    (R.contrary m p c k).Finite := by
  classical
  let U := restrictTotalDegree (Sampled.Var n) ℝ k
  let b := Module.finBasis ℝ U
  apply (R.finite_list m p c h N e (fun i => (b i).val)).subset
  rintro s ⟨a,f,g,d,u⟩
  let F : U := ⟨f,(mem_restrictTotalDegree _ k f).mpr g⟩
  have w : linear (fun i => (b i).val) (fun i => b.repr F i) = f := by
    have t := congrArg U.subtype (b.sum_repr F)
    simp only [map_sum,map_smul,Submodule.subtype_apply,smul_eq_C_mul] at t
    exact t
  refine ⟨a,fun i => b.repr F i,?_⟩
  rw [w]
  exact ⟨d,u⟩

/-- No countability assumption on the real coefficients. The clock list is fixed. -/
theorem countable (h : m.Valid p) (N : p.2.pair ≠ 0)
    (e : ∀ᶠ x in atTop, R.Exact m p c x) :
    {s : ℝ | 0 < s ∧ ¬R.Exact m p c s}.Countable := by
  apply (Set.countable_iUnion (fun k => (R.finite_degree m p c h N e k).countable)).mono
  rintro s ⟨a,b⟩
  unfold Exact at b
  push Not at b
  obtain ⟨f,u,v⟩ := b
  exact Set.mem_iUnion.mpr ⟨f.totalDegree,a,f,le_rfl,u,v⟩

end Path

end
end Three.ScaleRay
