module

public import ThreeBody.SpatialNamesHalting

/-! # No total a priori predictor of a positive late distance floor -/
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

open Tidal.Isosceles.Example
variable {D : Set ℝ} {f : ℝ → Triple3}

lemma stopped (h : gap n < value c) : Stops c n := by
  have hp := (gap_pos n).trans h
  have hh : Seen c := seen_iff.mpr (positive.mp hp.ne')
  open Classical in
    have hw := @Nat.find_spec _ _ hh
    rw [value,dite_eq_left hh] at h
    have hl : Nat.find hh ≤ n := by
      by_contra! he
      exact h.not_ge (prior (by omega))
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hw
    exact Option.isSome_iff_exists.mpr ⟨x,evaln_mono hl hx⟩

/-- A lower floor can start at an arbitrarily late time. -/
def Reserve (c : Code) (n : ℕ) : Prop :=
  ∃ D f, Launch c D f ∧ ∃ T, ∀ t ≥ T, gap n ≤ Tidal.BoundedPair.lengthAt f t

theorem reserve_forces (h : Reserve c n) : gap n < value c := by
  obtain ⟨D,f,H,T,hT⟩ := h
  have i := launch_iff.mp H
  obtain ⟨t,ht,hr⟩ := i.visit (le_max_left 0 T)
  have hm := hT t ((le_max_right 0 T).trans ht.1.le)
  have hz := (gap_pos n).trans_le hm
  have hi := hm.trans_lt (hr.resolve_left hz.ne')
  have hp : 0 ≤ value c := by
    rcases dyadic c with h|⟨k,h⟩
    · exact h.ge
    · rw [h]; exact (gap_pos _).le
  have hu := (le_abs_self (value c)).trans (bound c)
  exact hi.trans_le (by nlinarith only [hp,hu])

theorem no_modulus :
    ¬ ∃ b : Code → ℕ, Computable b ∧ ∀ c, (eval c 0).Dom → gap (b c) < value c := by
  rintro ⟨b,hb,h⟩
  have ht : Computable (fun c => (evaln (b c) c 0).isSome) :=
    Primrec.option_isSome.to_comp.comp
      (primrec_evaln.to_comp.comp ((hb.pair Computable.id).pair (Computable.const 0)))
  have hp : ComputablePred (fun c => (evaln (b c) c 0).isSome = true) :=
    ⟨inferInstance,by simpa using ht⟩
  apply ComputablePred.halting_problem 0
  exact hp.of_eq fun c => ⟨fun he => seen_iff.mp ⟨b c,he⟩,fun he => stopped (h c he)⟩

/-- Even a total predictor that owes accuracy only on the separated
instances cannot give a guaranteed exponent for a late lower bound. -/
theorem no_reserve_budget :
    ¬ ∃ b : Code → ℕ, Computable b ∧ ∀ c, Annulus c → Reserve c (b c) := by
  rintro ⟨b,hb,h⟩
  exact no_modulus ⟨b,hb,fun c hc => reserve_forces (h c (annulus_iff.mpr hc))⟩

end Names

end ThreeBody.Space
