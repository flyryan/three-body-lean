import RightValueFinal

/-! Divide by one of the two rates with the smaller order of vanishing. -/
namespace Three.RightScale
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


structure Scale (P : LineValue.Point K F) (H : F → F) (z r x t : F)
    (α γ δ : K) : Prop where
  nz : t≠0
  radial : Value P (r/t) α
  weight : Value P (x/t) γ
  log : Value P (H t/t) δ
  small : Value P (z^2/t) 0
  nonzero : α≠0 ∨ γ≠0

lemma choose [CharZero F] [CharZero K] (u : LineTame.Data P H z) (p : x≠0)
    (o : Value P (z^2/x) 0) (r : F) :
    ∃ t α γ δ, Scale P H z r x t α γ δ := by
  by_cases n:r/x∈P.S
  · obtain ⟨α,a⟩:=u.full _ n
    obtain ⟨δ,b⟩:=u.value p
    exact ⟨x,α,1,δ,p,a,by rw [div_self p];exact P.one,b,o,.inr one_ne_zero⟩
  have j:r≠0:=by
    intro k
    rw [k,zero_div] at n
    exact n P.S.zero_mem
  have e:=inverse_at_pole n
  rw [inv_div] at e
  obtain ⟨δ,b⟩:=u.value j
  have h:=o.mul e
  rw [show z^2/x*(x/r)=z^2/r by field_simp,zero_mul] at h
  exact ⟨r,1,0,δ,j,by rw [div_self j];exact P.one,e,b,h,.inl one_ne_zero⟩

lemma remove (f₀ : Germ P z a A) (g₀ : Germ P z b B) (j : Value P (z^2/t) 0)
    (k : A=2*B) : Value P ((a-2*b)/t) 0 := by
  obtain ⟨f,l,h⟩:=f₀.error
  obtain ⟨g,m,n⟩:=g₀.error
  rw [h,n,k,map_mul,map_ofNat]
  have r:=small_product j (P.S.sub_mem l (P.S.mul_mem (two P).reg m))
  convert r using 1
  ring

end
end Three.RightScale
