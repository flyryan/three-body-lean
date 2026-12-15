module

public import ThreeBody.SpatialNamesAlternatives

/-! # An undecidability boundary for programs giving initial velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Names
open Enclosures
open Nat.Partrec (Code)
open Nat.Partrec.Code
variable {c : Code} {n k : ℕ}

/-- Every instance gives the outer escape and a bounded pair. The extra
positive lower separation can be recognized, but cannot be decided. An
exact collision in the first four units cannot even be semidecided. -/
theorem limits :
    REPred Annulus ∧ ¬ ComputablePred Annulus ∧ ¬ REPred Collision ∧
    ¬ ComputablePred Collision ∧
    ¬ ComputablePred (fun c => ∃ n, Hit c n = true) := by
  have ha : REPred Annulus := (ComputablePred.halting_problem_re 0).of_eq
    fun _ => annulus_iff.symm
  have hn : ¬ ComputablePred Annulus :=
    fun h => ComputablePred.halting_problem 0 (h.of_eq fun _ => annulus_iff)
  have hc : ¬ REPred Collision :=
    fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq fun _ => collision_iff)
  exact ⟨ha,hn,hc,fun h => hc h.to_re,fun h => hn (h.of_eq fun _ => hit_iff)⟩

/-- This formulation permits reading the whole code, in addition to
requesting an arbitrary number of intervals. All the inputs are valid. -/
theorem no_classifier :
    ¬ ∃ test : Code → Bool, Computable test ∧
      ∀ c D f, Launch c D f →
        (test c = true ↔ ∃ t ∈ Ioo (0:ℝ) 4, (f t).2.1 = (f t).2.2) := by
  rintro ⟨test,ht,h⟩
  have hp : ComputablePred (fun c => test c = true) :=
    ⟨inferInstance,by simpa using ht⟩
  apply limits.2.2.2.1
  apply hp.of_eq
  intro c
  obtain ⟨D,f,H⟩ := exists_launch c
  rw [h c D f H]
  simpa only [zero_add] using (every_launch H).2 0 le_rfl

end Names

end ThreeBody.Space
