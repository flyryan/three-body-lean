import RightValueRead

/-! At the residual equilibrium the weight vanishes to normalized order one. -/
namespace Three.RightValue
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


variable [CharZero K] [CharZero F]

lemma faster (u : LineTame.Data P H z)
    (h : SpaceRows.System C H r w x) (j : Value P r 0) (k : Value P w (-2)) :
    Value P (z^2/x) 0 := by
  have n:=h.active
  have v:=u.nz
  have e : ratio H (z^2/x)=2-(r-2*w-3):=by
    unfold ratio
    rw [div_eq_mul_inv (z^2),prodD u.law,pow_two,prodD u.law z,u.hz,
      LineResidue.inv u.law n,h.third]
    field_simp
    ring
  have i : Value P (ratio H (z^2/x)) ((1:ℚ):K):=by
    rw [e]
    convert (two P).sub ((j.sub ((two P).mul k)).sub (three P)) using 1
    norm_num
  have l:=u.no_pole i (by norm_num)
  obtain ⟨b,a⟩:=u.full _ l
  by_cases e:b=0
  · exact e ▸ a
  have o:=i.unique (unit_value u.quiet l (a.unit e))
  norm_num at o

theorem residual (u : LineTame.Data P H z) (q : RightGerm.Table P z C A B)
    (g : Allowed A B) (h : SpaceRows.System C H r w x) :
    Value P r 0 ∧ Value P w (-2) ∧ Value P x 0 ∧ 2*A=3 ∧ 4*B-5≠0 ∧ Value P (z^2/x) 0 := by
  obtain ⟨ρ,ω,χ,j,k,v⟩:=RightBound.all u q h
  obtain ⟨a,b,c,d⟩:=RightValue.read u.quiet q h j k v
  obtain ⟨rfl,rfl,rfl,t,f⟩:=RightSolve.unique g a b c d
  exact ⟨j,k,v,t,f,faster u h j k⟩

end
end Three.RightValue
