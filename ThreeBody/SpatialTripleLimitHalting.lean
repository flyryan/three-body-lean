module

public import ThreeBody.SpatialTripleLimitDichotomy

/-! # Triple collapse cannot be semidecided on these rational velocity programs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable (hg : 0<G) (hle : G≤9*√2)
include hle

/-- Every speed is rational and the map requesting a finite precision
is primitive recursive. A finite fraction for the exact value need not
be uniformly available from the code. -/
theorem limits :
    ¬REPred (Collapse G hg) ∧ ¬ComputablePred (Collapse G hg) ∧
    REPred (Reaches G hg) ∧ ¬ComputablePred (Reaches G hg) ∧
    REPred (Future G hg) ∧ ¬ComputablePred (Future G hg) := by
  have h := ComputablePred.halting_problem_re 0
  have hn := ComputablePred.halting_problem 0
  have hc : ¬REPred (Collapse G hg) :=
    fun hp => ComputablePred.halting_problem_not_re 0 (hp.of_eq (triple_iff hg hle))
  exact ⟨hc,fun hp => hc hp.to_re,h.of_eq fun c => (at_one hg hle c).symm,
    fun hp => hn (hp.of_eq (at_one hg hle)),
    h.of_eq fun c => (future_iff hg hle c).symm,
    fun hp => hn (hp.of_eq (future_iff hg hle))⟩

theorem no_classifier :
    ¬∃ test : Code → Bool, Computable test ∧
      ∀ c D f, Launch G hg c D f → (test c=true ↔ 1∈D) := by
  rintro ⟨test,ht,h⟩
  have hp : ComputablePred (fun c => test c=true) := ⟨inferInstance,by simpa using ht⟩
  apply ComputablePred.halting_problem 0
  apply hp.of_eq
  intro c
  obtain ⟨D,f,H⟩ := exists_launch hg c
  exact (h c D f H).trans (reach_iff hg hle H)

/-- Even a total predictor required to say something useful only on
complete futures cannot give a sufficient fixed test budget. -/
theorem no_budget (check : Code → ℕ → Bool) (hc : Computable₂ check)
    (sound : ∀ c b, check c b=true → Reaches G hg c) :
    ¬∃ budget : Code → ℕ, Computable budget ∧
      ∀ c, Future G hg c → check c (budget c)=true := by
  rintro ⟨b,hb,h⟩
  apply no_classifier hg hle
  refine ⟨fun c => check c (b c),hc.comp Computable.id hb,?_⟩
  intro c D f H
  rw [reach_iff hg hle H]
  exact ⟨fun hh => (at_one hg hle c).mp (sound c (b c) hh),
    fun hh => h c ((future_iff hg hle c).mpr hh)⟩

end TripleLimit
end ThreeBody.Space
