module

public import ThreeBody.SpatialInputProgram

/-! # A limit on series order even when a global solution is known -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace Problem

variable (d : Problem)

def limited (T ε : ℚ) (limit : ℕ) : Option Result :=
  if h : d.Valid then
    if 0 < ε then
      (d.system h).ask (fromTrio d.X) (fromTrio d.V) (d.ordinary h) (known T) ε limit
    else none
  else none

variable {d} {D : Set ℝ} {f : ℝ → Triple3} {T ε : ℚ} {l : ℕ} {y : Result}

theorem limited_ok (ho : d.limited T ε l = some y) :
    ∃ h : d.Valid, 0 < ε ∧ ∀ D f, d.Flight h D f → y.Correct ε T D f := by
  unfold limited at ho
  split at ho
  next h =>
    split at ho
    next he =>
      refine ⟨h,he,fun D f H => ?_⟩
      rw [←Number.val_known T]
      exact System.certified _ (d.as_input h H) he ho
    contradiction
  contradiction

theorem limited_iff (h : d.Valid) (H : d.Flight h D f) (T : ℚ) (he : 0 < ε) :
    (T:ℝ) ∈ D ↔ ∃ y, ∀ᶠ l in atTop, d.limited T ε l = some y := by
  simp only [limited,h,he,dite_true,ite_true]
  rw [←Number.val_known T]
  exact System.complete _ (d.as_input h H) he

end Problem

end ThreeBody.Space.Enclosures
