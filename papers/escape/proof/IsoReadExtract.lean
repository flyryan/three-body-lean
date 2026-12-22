import IsoReadBasic

/-! Make a lower-order polynomial term disappear without a series expansion. -/
namespace Three.IsoRead
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineWall IsoIndicial IsoTaylor
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r X Y : K} {H : E → E}
  {m t : Row E} {q p h : Row K}
  {n i : ℕ} {c A B : K}


variable [CharZero K] [CharZero E]

theorem eliminate (u : Data P H z) (lo : i<n)
    (v : Value P ((lin P q l H (L-P.i l)+P.i A*z^i)/z^n) X) :
    LineWall.Silent P H (P.i (q.indicial l n)*L/z^n-P.i X) := by
  have x := v.sub (P.const X)
  rw [sub_self] at x
  have r := LineWall.Silent.pure u.law x
  have w := derivative u q l (L-P.i l) n
  have y := u.site.low n i lo A
  have d := u.site.low n 0 (lt_of_le_of_lt (Nat.zero_le i) lo)
    (q.indicial l n*l)
  rw [pow_zero,mul_one,map_mul] at d
  convert (((r.sub u.law y).sub u.law w).add u.law d) using 1
  ring

end
end Three.IsoRead
