module

public import ThreeBody.SpatialPositiveDecision

/-! # Position predictions for the enlarged range of times -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

open Arithmetic

theorem answerable (ht : d.advanced h T bits = true) (he : 0 < ε) :
    (d.system h).CanAnswer (fromTrio d.X) (fromTrio d.V) (d.ordinary h) (known T) ε := by
  obtain ⟨D,f,H⟩ := d.flight h
  rw [System.can_answer _ (d.as_input h H) he,Number.val_known]
  exact d.advanced_time h H ht

/-- A true test guarantees termination of the search, without giving a
practical bound on the cost of computing an answer. -/
def secure (T ε : ℚ) (bits : ℕ) : Option Result :=
  if he : 0 < ε then
    if ht : d.advanced h T bits then
      some ((d.system h).answer (fromTrio d.X) (fromTrio d.V) (d.ordinary h)
        (known T) ε (d.answerable h ht he))
    else none
  else none

theorem secure_iff (he : 0 < ε) :
    (d.secure h T ε bits).isSome = true ↔ d.advanced h T bits = true := by
  rw [secure,dite_eq_left he]
  split <;> simp_all

theorem secure_ok (H : d.Flight h D f) {y : Result}
    (hy : d.secure h T ε bits = some y) : y.Correct ε T D f := by
  unfold secure at hy
  split at hy
  · next he =>
    split at hy
    · next ht =>
      rw [←Option.some.inj hy]
      have ha := System.answer_ok (d.ordinary h) (d.as_input h H) he (d.answerable h ht he)
      rwa [Number.val_known] at ha
    contradiction
  contradiction

theorem secure_extends (he : 0 < ε) {y : Result} (hc : d.certified h T ε = some y)
    (n : ℕ) : d.secure h T ε n = some y := by
  have hg := (d.certified_iff h T he).mp (by simp [hc])
  rw [certified,dite_eq_left he,dite_eq_left hg] at hc
  rw [secure,dite_eq_left he,dite_eq_left (d.includes h hg n)]
  exact hc

end Enclosures.Problem

end ThreeBody.Space
