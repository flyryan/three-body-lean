module

public import ThreeBody.SpatialSpinTest

/-! # The physical guarantee on the program for rational input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace Problem

variable {d : Problem} {T ε : ℚ} {limit : ℕ} {y : Result}
  {f : ℝ → Triple3} {D : Set ℝ}

theorem run_ok (h : d.Valid) (H : d.Flight h D f) (hy : d.run T ε limit = some y) :
    y.Correct ε T D f := by
  have he := (d.checked_input hy).2
  have hf := d.as_input h H
  rw [run,dite_eq_left h,dite_eq_left he] at hy
  rw [←Number.val_known T]
  by_cases hs : d.spin h = true
  · simp only [hs,dite_true] at hy
    rw [←Option.some.inj hy]
    exact System.answer_ok (d.ordinary h) hf he _
  dsimp only at hy
  rw [dite_eq_right hs] at hy
  exact System.certified _ hf he hy

theorem always (h : d.Valid) (hs : d.spin h = true) (T : ℚ) (he : 0 < ε) :
    ∃ y, ∀ limit, d.run T ε limit = some y := by
  refine ⟨(d.system h).predict _ _ (d.ordinary h) (d.spin_ok h hs) (known T) ε he,?_⟩
  intro l
  simp only [run,h,he,hs,dite_true]

theorem eventually_iff (h : d.Valid) (H : d.Flight h D f) (T : ℚ) (he : 0 < ε) :
    (T:ℝ) ∈ D ↔ ∃ y, ∀ᶠ limit in atTop, d.run T ε limit = some y := by
  constructor
  · intro ht
    by_cases hs : d.spin h = true
    · obtain ⟨z,hz⟩ := always h hs T he
      exact ⟨z,Eventually.of_forall hz⟩
    rw [←Number.val_known T] at ht
    obtain ⟨z,hz⟩ := (System.complete (d.ordinary h) (d.as_input h H) he).mp ht
    refine ⟨z,?_⟩
    filter_upwards [hz] with l hl
    rw [run,dite_eq_left h,dite_eq_left he]
    dsimp only
    rw [dite_eq_right hs]
    exact hl
  rintro ⟨z,hz⟩
  obtain ⟨_,ho⟩ := hz.exists
  exact (run_ok h H ho).2.1

/-- One program for all rational data, including zero angular momentum.
A finite level can fail. Every returned answer obeys the physical error
bound, and all high enough levels succeed for every attainable time. -/
theorem prediction (h : d.Valid) :
    ∃ D f, d.Flight h D f ∧ ∀ (T ε : ℚ), 0 < ε →
      (∀ l y, d.run T ε l = some y → y.Correct ε T D f) ∧
      ((T:ℝ) ∈ D ↔ ∃ y, ∀ᶠ l in atTop, d.run T ε l = some y) ∧
      (d.spin h = true → ∃ y, ∀ l, d.run T ε l = some y) := by
  obtain ⟨D,f,H⟩ := d.flight h
  exact ⟨D,f,H,fun T _ he => ⟨fun _ _ => run_ok h H,
    eventually_iff h H T he,fun hs => always h hs T he⟩⟩

end Problem

end ThreeBody.Space.Enclosures
