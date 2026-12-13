module

public import ThreeBody.SpatialExactWindow
public import ThreeBody.SpatialSpinCriterion

/-! # Finite forecasts selected before the trajectory calculation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace Problem
variable (d : Problem) (h : d.Valid) (T : ℚ) {ε : ℚ}

/-- The test precedes all path construction. A false result is inconclusive. -/
def guaranteed (T : ℚ) := d.spin h || d.protectedTime h T

theorem guaranteed_time {D : Set ℝ} {f : ℝ → Triple3}
    (H : d.Flight h D f) (ht : d.guaranteed h T = true) : (T:ℝ) ∈ D := by
  rw [guaranteed,Bool.or_eq_true] at ht
  rcases ht with hs|hp
  · obtain ⟨x,y,hxy⟩ := d.spin_ok h hs
    rw [fromTrio_ok,fromTrio_ok] at hxy
    rw [H.all x y hxy]
    exact mem_univ _
  exact d.protected_position h H T hp

theorem enough (ht : d.guaranteed h T = true) (he : 0 < ε) :
    (d.system h).CanAnswer (fromTrio d.X) (fromTrio d.V) (d.ordinary h) (known T) ε := by
  obtain ⟨D,f,H⟩ := d.flight h
  rw [System.can_answer _ (d.as_input h H) he,Number.val_known]
  exact d.guaranteed_time h T H ht

/-- Either decline immediately or perform a search proved to terminate. -/
def certified (T ε : ℚ) : Option Result :=
  if he : 0 < ε then
    if ht : d.guaranteed h T then
      some ((d.system h).answer (fromTrio d.X) (fromTrio d.V) (d.ordinary h)
        (known T) ε (d.enough h T ht he))
    else none
  else none

theorem certified_iff (he : 0 < ε) :
    (d.certified h T ε).isSome = true ↔ d.guaranteed h T = true := by
  rw [certified,dite_eq_left he]
  split <;> simp_all

theorem certified_ok {D : Set ℝ} {f : ℝ → Triple3} (H : d.Flight h D f)
    {y : Result} (hy : d.certified h T ε = some y) : y.Correct ε T D f := by
  unfold certified at hy
  split at hy
  · next he =>
    split at hy
    · next ht =>
      rw [←Option.some.inj hy]
      have ha := System.answer_ok (d.ordinary h) (d.as_input h H) he (d.enough h T ht he)
      rwa [Number.val_known] at ha
    contradiction
  contradiction

end Problem

end ThreeBody.Space.Enclosures
