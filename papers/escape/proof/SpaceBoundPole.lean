import SpaceBoundSmall

/-! A pole in the radial slope makes the cubic contribution in the second row impossible. -/
namespace Three.SpaceBound
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame LinePole
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero K] [CharZero F]

omit [CharZero F] in
lemma radial_value (h : SpaceRows.System C H r w x)
    (v : Value P (w/r) (1/2)) (d : Value P (H r/r^2) 0) (n : r≠0) :
    Value P (radial C r w x/r^2) (1/2) := by
  convert d.add v using 1
  · rw [h.first]
    field_simp
    ring
  · ring

omit [CharZero F] in
lemma weight (q : Table P C) (t : Value P r⁻¹ 0)
    (v : Value P (w/r) (1/2)) (a : Value P (radial C r w x/r^2) (1/2)) (n : r≠0) :
    Value P (x/r^2) (-(1/2)) := by
  have h:=(((a.sub (q.α.mul t)).sub ((q.β.mul v).mul t)).sub (q.θ.mul (t.pow 2))).div
    q.γ (by norm_num)
  have f:=q.γ.ne (by norm_num)
  convert h using 1
  · unfold radial
    field_simp
    ring
  · norm_num

lemma regular (a : Data P H z) (q : Table P C)
    (h : SpaceRows.System C H r w x) : r∈P.S := by
  by_contra j
  have n:r≠0:=fun o=>j (o.symm ▸ P.S.zero_mem)
  have t:=inverse_at_pole j
  have v:=divided a h n t
  have d:=first_small a n t
  have e:=second_small a n t v
  have k:=radial_value h v d n
  have u:=weight q t v k n
  have p : Value P ((C.K+C.L*r⁻¹)*(x/r^2)) (1/2) := by
    convert (q.K.add (q.L.mul t)).mul u using 1
    ring
  have b:=((((e.sub ((P.nat 4).mul t)).add (((two P).mul (v.pow 2)).mul t)).add
    (((P.nat 6).mul v).mul (t.pow 2))).add ((P.nat 4).mul (t.pow 3))).add
    (((P.nat 4).mul k).mul t)
  have y: Value P ((C.K+C.L*r⁻¹)*(x/r^2)) 0 := by
    convert b using 1
    · rw [h.second]
      push_cast
      field_simp
      ring
    · ring
  have c:=p.unique y
  norm_num at c

end
end Three.SpaceBound
