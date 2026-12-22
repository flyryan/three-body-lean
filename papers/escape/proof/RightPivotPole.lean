import RightGermFinal

/-! At a pole of the radial rate, the determinant has a nonzero leading term. -/
namespace Three.RightPivot
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpacePivot
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


lemma at_pole (q : RightGerm.Table P z C A B) (g : Allowed A B)
    (h : r∉P.S) : det C r ≠ 0 := by
  have n:r≠0:=fun o=>h (o.symm ▸ P.S.zero_mem)
  have u:=inverse_at_pole h
  have v:=(((q.β.value.mul u).sub P.one).mul (q.t₁.value.add (q.t₀.value.mul u))).sub
    ((q.γ.value.mul (q.q₁.value.add (q.q₀.value.mul u))).mul u)
  have a: Value P (det C r*r⁻¹^2) (-(3*A+B-2)) := by
    convert v using 1
    · unfold det
      field_simp
    · ring
  exact fun e=>a.ne (neg_ne_zero.mpr g.lead) (by rw [e,zero_mul])

lemma det_value (q : RightGerm.Table P z C A B) (h : Value P r ρ) :
    Value P (det C r) (-((3*A+B-2)*ρ^2+(5*B-25)*ρ+(22-18*A+4*B))) := by
  have k:=((q.β.value.sub h).mul ((q.t₁.value.mul h).add q.t₀.value)).sub
    (q.γ.value.mul ((q.q₁.value.mul h).add q.q₀.value))
  convert k using 1
  · rfl
  · ring

lemma first_value (q : RightGerm.Table P z C A B) (h : Value P r ρ) (d : Value P (H r) 0) :
    Value P (first C H r+2*det C r)
      ((2*(A+6))*ρ^2+(A+6)*ρ+(9-6*A)) := by
  have l:=((((d.sub (q.α.value.mul h)).sub q.θ.value).mul
    ((q.t₁.value.mul h).add q.t₀.value))).add
    (q.γ.value.mul (((q.p₂.value.mul (h.pow 2)).add (q.p₁.value.mul h)).add q.p₀.value))
  convert l.add ((SpaceBound.two P).mul (RightPivot.det_value q h)) using 1
  · rfl
  · ring

end
end Three.RightPivot
