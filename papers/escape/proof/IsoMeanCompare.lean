import IsoMeanRational

/-! Read the same four coefficients at opposite ends of the rational line. -/
namespace Three.IsoMean
noncomputable section
open LineValue LineTame IsoRead IsoEnds LineAverage LinePolynomial LineChart
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n d : ℕ}
  {P Q : LineValue.Point K E} {G H : E → E}
  {R z x : E} {e l A B C D X Y : K}
  {F : Fin (n+1) → E} {i : K →+* E} {j : FieldOf K →+* E}


theorem reverse_read (v : Data P H R⁻¹)
    (r : x=P.i 2*R^2+P.i A*R+P.i C+P.i l/R) :
    Digit P H R⁻¹ (R⁻¹^2*x) 2 C := by
  have a := v.site.low 2 0 (by decide) 2
  have b := v.site.low 2 1 (by decide) A
  have c := LineWall.Silent.pure v.law
    (show Value P (P.i l*R⁻¹) 0 by simpa only [mul_zero] using (P.const l).mul v.vanish)
  have n : R≠0 := by simpa using v.nz
  unfold Digit
  convert ((a.add v.law b).add v.law c) using 1
  rw [r]
  field_simp
  ring

theorem direct_read (u : Data P H R)
    (r : x=P.i 2*R^2+P.i A*R+P.i C+P.i l/R) :
    Value P ((R*x-P.i l)/R) C ∧ Digit P H R (R*x) 3 2 := by
  have a := u.site.low 3 0 (by decide) l
  have b := u.site.low 3 1 (by decide) C
  have c := u.site.low 3 2 (by decide) A
  constructor
  · have j := (((P.const 2).mul (u.vanish.pow 2)).add ((P.const A).mul u.vanish)).add (P.const C)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at j
    convert j using 1
    rw [r]
    field_simp [u.nz]
    ring
  unfold Digit
  convert ((a.add u.law b).add u.law c) using 1
  rw [r]
  field_simp [u.nz]
  ring

end
end Three.IsoMean
