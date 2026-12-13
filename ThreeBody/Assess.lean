module

public import ThreeBody.ExactDirection

/-! # The combined exact velocity test -/
@[expose] public section
namespace ThreeBody.Exact.Parameters
variable {n : ℕ} (p : Parameters) {Q V : Triple n}

/-- Check the direction of all three sides in both orientations when
energy, radial speed and shape change have left the answer open. -/
def assess (Q V : Triple n) : Verdict :=
  if p.resolve Q V = .undecided ∧ p.rejectsTurn Q V = true then .noDirect .pairTurn
  else p.resolve Q V

theorem assess_correct (Q V : Triple n) : p.Meaning Q V (p.assess Q V) := by
  unfold assess
  split
  next h => exact p.turn_exclusion h.2
  exact p.resolve_correct Q V

theorem keeps (h : p.resolve Q V ≠ .undecided) : p.assess Q V = p.resolve Q V := by
  rw [assess,ite_eq_right (fun hh => h hh.1)]

theorem assess_undecided (Q V : Triple n) :
    p.assess Q V = .undecided ↔
      (p.Remains Q V ∧ p.improves Q V ≠ true) ∧ p.rejectsTurn Q V ≠ true := by
  rw [assess,← p.remaining_iff Q V]
  split
  next h => simp [h.2]
  next h =>
    exact ⟨fun hu => ⟨hu,fun hh => h ⟨hu,hh⟩⟩,And.left⟩

theorem complete_assess (h : regular Q = true)
    (known : p.radial Q V = true ∨ equalSides Q = true) :
    (p.assess Q V = .direct ↔ p.Direct Q V) ∧
    ((p.assess Q V).negative = true ↔ ¬p.Direct Q V) := by
  have hc := p.complete_resolve h known
  have hn : p.resolve Q V ≠ .undecided := by
    intro hu
    have hh := hc.2.mpr (mt hc.1.mpr (by simp [hu]))
    simp [hu,Verdict.negative] at hh
  rw [p.keeps hn]
  exact hc

end ThreeBody.Exact.Parameters
