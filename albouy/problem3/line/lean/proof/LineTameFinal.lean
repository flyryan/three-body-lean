import LineTamePole

/-! Local derivative test, strict sign of the normalized order, and cancellation of indicial factors. -/
namespace Three.LineTame
noncomputable section
open ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {z x y : E} {H D : E → E} {q : ℚ}


theorem Data.site (u : Data P H z) : LineWall.At P H z :=
  { u.quiet with
    test := fun y _ h => h.unique (u.quiet.small y (u.detect h.reg))
    vanish := u.vanish
    nz := u.nz
    hz := u.hz
    constant := u.fixed }

theorem Data.no_pole (u : Data P H z) (h : Value P (ratio H x) (q:K))
    (s : 0 ≤ q) : x ∈ P.S := by
  by_contra p
  obtain ⟨r,n,h₁⟩ := u.pole p
  have e : r = q := by exact_mod_cast h₁.unique h
  exact n.not_ge (e.symm ▸ s)

theorem Data.positive (u : Data P H z) (h : Value P x 0) (n : x≠0) :
    ∃ q : ℚ, 0<q ∧ Value P (ratio H x) (q:K) := by
  obtain ⟨q,l,t,k⟩ := u.finite h.reg n
  exact ⟨q,lt_of_le_of_ne l (fun g => inverse_unit h n (k g.symm)),t⟩

omit [CharZero K] [CharZero E] in
theorem split (n : x≠0) (d : Law H)
    (s : H x=x) (y : E) (m : ℕ) :
    H (y/x^m) = (H y-(m:E)*y)/x^m := by
  rw [div_eq_mul_inv,prodD d,LineResidue.inv d (pow_ne_zero _ n)]
  have k := LogPole.powers d x m
  rw [s] at k
  have g : H (x^m) = (m:E)*x^m := by
    apply mul_left_cancel₀ n
    linear_combination k
  rw [g]
  field_simp
  ring

theorem Data.residue (u : Data P H z) (m : ℕ) (y : E) (w : K)
    (h : Value P ((H y-(m:E)*y)/z^m) w) : w=0 := by
  apply u.site.test (y/z^m)
  rw [split u.nz u.law u.hz]
  exact h

end
end Three.LineTame
