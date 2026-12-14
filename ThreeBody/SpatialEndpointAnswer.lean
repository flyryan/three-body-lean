module

public import ThreeBody.SpatialEndpointSearch

/-! # Certified position computation at the new endpoints -/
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

theorem date_answerable (ht : d.supported h T bits = true) (he : 0 < ε) :
    (d.system h).CanAnswer (fromTrio d.X) (fromTrio d.V) (d.ordinary h) (known T) ε := by
  obtain ⟨D,f,H⟩ := d.flight h
  rw [System.can_answer _ (d.as_input h H) he,Number.val_known]
  exact d.supported_ok h H ht

/-- A true test guarantees termination of the search, without giving a
practical bound on the cost of computing an answer. -/
def forecast (T ε : ℚ) (bits : ℕ) : Option Result :=
  if he : 0 < ε then
    if ht : d.supported h T bits then
      some ((d.system h).answer (fromTrio d.X) (fromTrio d.V) (d.ordinary h)
        (known T) ε (d.date_answerable h ht he))
    else none
  else none

theorem forecast_iff (he : 0 < ε) :
    (d.forecast h T ε bits).isSome = true ↔ d.supported h T bits = true := by
  rw [forecast,dite_eq_left he]
  split <;> simp_all

theorem forecast_ok (H : d.Flight h D f) {y : Result}
    (hy : d.forecast h T ε bits = some y) : y.Correct ε T D f := by
  unfold forecast at hy
  split at hy
  · next he =>
    split at hy
    · next ht =>
      rw [←Option.some.inj hy]
      have ha := System.answer_ok (d.ordinary h) (d.as_input h H) he (d.date_answerable h ht he)
      rwa [Number.val_known] at ha
    contradiction
  contradiction

theorem forecast_extends (he : 0 < ε) {y : Result} (hc : d.secure h T ε bits = some y) :
    d.forecast h T ε bits = some y := by
  have hg := (d.secure_iff (T := T) (bits := bits) h he).mp (by simp [hc])
  rw [secure,dite_eq_left he,dite_eq_left hg] at hc
  have hp : d.supported h T bits = true := by simp [supported,hg]
  rw [forecast,dite_eq_left he,dite_eq_left hp]
  exact hc

theorem forecast_complete (H : d.Flight h D f) (ht : 0 ≤ T) (he : 0 < ε)
    (hc : d.outcome h = .complete) (n : ℕ) :
    ∃ y, d.forecast h T ε n = some y ∧ y.Correct ε T D f := by
  have hg : d.staticFuture h = true := by
    by_contra! hn
    simp only [outcome,Bool.eq_false_iff.mpr hn,Bool.false_eq_true,ite_false] at hc
    split at hc <;> contradiction
  have hp : d.supported h T n = true := by simp [supported,dateSafe,ht,hg]
  have hh := (d.forecast_iff h he).mpr hp
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hh
  exact ⟨y,hy,d.forecast_ok h H hy⟩

end Enclosures.Problem

end ThreeBody.Space
