import SpacePivotFinal

/-! At a radial pole the logarithmic derivative controls both scaled derivatives. -/
namespace Three.SpaceBound
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame LinePole
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}



lemma two (P : LineValue.Point K F) : Value P 2 2 := by simpa using P.nat 2
lemma three (P : LineValue.Point K F) : Value P 3 3 := by simpa using P.nat 3

variable [CharZero K] [CharZero F]

lemma divided (a : Data P H z) (h : SpaceRows.System C H r w x)
    (n : r≠0) (v : Value P r⁻¹ 0) : Value P (w/r) (1/2) := by
  obtain ⟨δ,d⟩:=a.value h.active
  have e : ratio H x = r-2*w-3:=by
    rw [ratio,h.third,mul_div_cancel_right₀ _ h.active]
  rw [e] at d
  have m:=(P.one.sub ((d.add (three P)).mul v)).div (two P) (by norm_num)
  convert m using 1
  · field_simp
    ring
  · ring

lemma first_small (a : Data P H z) (n : r≠0) (v : Value P r⁻¹ 0) :
    Value P (H r/r^2) 0 := by
  obtain ⟨δ,d⟩:=a.value n
  convert d.mul v using 1
  · rw [ratio];field_simp
  · ring

lemma second_small (a : Data P H z) (n : r≠0) (v : Value P r⁻¹ 0)
    (h : Value P (w/r) (1/2)) : Value P (H w/r^3) 0 := by
  have k:w≠0:=fun o=>h.ne (by norm_num) (by rw [o,zero_div])
  obtain ⟨δ,d⟩:=a.value k
  convert (d.mul h).mul (v.pow 2) using 1
  · rw [ratio];field_simp
  · ring

end
end Three.SpaceBound
