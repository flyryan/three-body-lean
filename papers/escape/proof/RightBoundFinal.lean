import RightBoundPole

/-! All three unknowns now have finite residues on the positive branch. -/
namespace Three.RightBound
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}

variable [CharZero K] [CharZero F]

lemma other (a : LineTame.Data P H z) (q : RightGerm.Table P z C A B)
    (h : SpaceRows.System C H r w x) (t : Value P r ρ) :
    ∃ ω χ,Value P w ω ∧ Value P x χ := by
  obtain ⟨δ,d⟩:=a.value h.active
  rw [ratio,h.third,mul_div_cancel_right₀ _ h.active] at d
  have m:=((t.sub (three P)).sub d).div (two P) (by norm_num)
  rw [show (r-3-(r-2*w-3))/2=w by ring] at m
  have n:=q.γ.value.ne (by norm_num)
  have v:=(((((a.quiet.small _ t.reg).add (t.mul m)).sub (q.α.value.mul t)).sub
    (q.β.value.mul m)).sub q.θ.value).div q.γ.value (by norm_num)
  have e:(H r+r*w-C.α*r-C.β*w-C.θ)/C.γ=x:=by
    rw [h.first,radial]
    field_simp
    ring
  rw [e] at v
  exact ⟨_,_,m,v⟩

theorem all (a : LineTame.Data P H z) (q : RightGerm.Table P z C A B) (h : SpaceRows.System C H r w x) :
    ∃ ρ ω χ,Value P r ρ ∧ Value P w ω ∧ Value P x χ := by
  obtain ⟨ρ,t⟩:=a.full _ (RightBound.regular a q h)
  obtain ⟨ω,χ,u,v⟩:=RightBound.other a q h t
  exact ⟨ρ,ω,χ,t,u,v⟩

end
end Three.RightBound
