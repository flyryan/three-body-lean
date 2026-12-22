import RightPivotFinal

/-! A pole of the radial rate is incompatible with the quadratic drift. -/
namespace Three.RightBound
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}

variable [CharZero K] [CharZero F]

omit [CharZero F] in
lemma weight (q : RightGerm.Table P z C A B) (t : Value P r⁻¹ 0)
    (v : Value P (w/r) (1/2)) (a : Value P (radial C r w x/r^2) (1/2)) (n : r≠0) :
    Value P (x/r^2) (1/2) := by
  have h:=(((a.sub (q.α.value.mul t)).sub ((q.β.value.mul v).mul t)).sub (q.θ.value.mul (t.pow 2))).div
    q.γ.value (by norm_num)
  have f:=q.γ.value.ne (by norm_num)
  convert h using 1
  · unfold radial
    field_simp
    ring
  · norm_num

lemma regular (a : LineTame.Data P H z) (q : RightGerm.Table P z C A B)
    (h : SpaceRows.System C H r w x) : r∈P.S := by
  by_contra j
  have n:r≠0:=fun o=>j (o.symm ▸ P.S.zero_mem)
  have t:=inverse_at_pole j
  have v:=divided a h n t
  have d:=first_small a n t
  have e:=second_small a n t v
  have k:=radial_value h v d n
  have u:=RightBound.weight q t v k n
  have p : Value P ((C.K+C.L*r⁻¹)*(x/r^2)) (-(1/2)) := by
    convert (q.K.value.add (q.L.value.mul t)).mul u using 1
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
end Three.RightBound
