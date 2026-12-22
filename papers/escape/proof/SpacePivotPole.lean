import SpacePivotLinear

/-! If the radial slope had a pole the normalized determinant would be a unit. -/
namespace Three.SpacePivot
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame 
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


lemma at_pole [CharZero K] (q : Table P C) (h : r∉P.S) : det C r ≠ 0 := by
  have n:r≠0:=fun o=>h (o.symm ▸ P.S.zero_mem)
  have u:=inverse_at_pole h
  have v:=(((q.β.mul u).sub P.one).mul (q.t₁.add (q.t₀.mul u))).sub
    ((q.γ.mul (q.q₁.add (q.q₀.mul u))).mul u)
  have a: Value P (det C r*r⁻¹^2) 2 := by
    convert v using 1
    · unfold det
      field_simp
    · norm_num
  exact fun e=>a.ne (by norm_num) (by rw [e,zero_mul])

lemma det_value (q : Table P C) (h : Value P r ρ) :
    Value P (det C r) ((3-ρ)*(-2*ρ+12)-(-1)*(-6*ρ+(-54))) :=
  ((q.β.sub h).mul ((q.t₁.mul h).add q.t₀)).sub
    (q.γ.mul ((q.q₁.mul h).add q.q₀))

lemma first_value (q : Table P C) (h : Value P r ρ) (d : Value P (H r) 0) :
    Value P (first C H r) (-(12*ρ^2-12)) := by
  have k:=((((d.sub (q.α.mul h)).sub q.θ).mul ((q.t₁.mul h).add q.t₀))).add
    (q.γ.mul (((q.p₂.mul (h.pow 2)).add (q.p₁.mul h)).add q.p₀))
  convert k using 1
  · rfl
  · ring

end
end Three.SpacePivot
