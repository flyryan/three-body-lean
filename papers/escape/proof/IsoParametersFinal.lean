import IsoParametersExpression

/-! A transcendental velocity ratio for the normalized parameters and transport law. -/
namespace Three.IsoParameters
noncomputable section
open IsoCover LinePole LogPole LineField Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {x y : E} {N : ℕ} {c : ℕ → E} {k j h r s : K}


variable (t : LineField.Chart φ D Z δ)
include t
theorem impossible (g : Input δ k j h r s) (n : 0<N) :
    ¬ Recurrence D (IsoResidue.along D Z (coordinate φ k j)) (energy φ k j h r s) N c := by
  rw [expression t.inj g.toShape]
  exact IsoCover.impossible t (g.fixed t.dz) n

theorem nonzero (g : Input δ k j h r s) : energy φ k j h r s ≠ 0 := by
  rw [expression t.inj g.toShape]
  exact IsoCover.nonzero t (g.fixed t.dz)

theorem transcendence {L : Type*} [Field L] {i : E →+* L} {F : L → L} {w : L}
    (g : Input δ k j h r s) (n : w≠0)
    (v : LineMinimal.Transport i D (IsoResidue.along D Z (coordinate φ k j))
      F w (energy φ k j h r s)) : ¬ AlgebraicOver i w := by
  intro e
  obtain ⟨m,y,c,z⟩:=LineMinimal.recurrence t.dx (IsoResidue.law t.dx t.dy) v n e
  exact impossible t g y z
end
end Three.IsoParameters
