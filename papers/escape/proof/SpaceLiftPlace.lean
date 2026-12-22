import SpaceMapFinal

/-! The origin place on a smaller differential field reads the ambient rational coefficients. -/
namespace Three.SpaceLift
noncomputable section
open Three RatioLocal SpaceRows Polynomial LineValue SpaceMap
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {F : Type} [Field F] {P : LineValue.Point K F}
  {i₀ : F →+* E} {a₀ b₀ : K} {C : SpaceRows.Row E}


structure Link (G : Clock D s) (P : LineValue.Point K F) (i : F →+* E) : Prop where
  constants : ∀ a,D a=0 → ∃ b,i (P.i b)=a
  coord : ∃ z,i z=s ∧ Value P z 0

def Lift (i : F →+* E) (P : LineValue.Point K F) (x : E) (a : K) :=
  ∃ y, i y=x ∧ Value P y a

lemma Link.eval (g : Link G P i₀) (h : regular G x a) :
    ∃ u, i₀ (P.i u)=a ∧ Lift i₀ P x u := by
  obtain ⟨p,rfl,rfl⟩:=h
  induction p using Polynomial.induction_on' with
  | add p q h l =>
    obtain ⟨u,r,j,k,y⟩:=h
    obtain ⟨v,f,d,m,t⟩:=l
    refine ⟨u+v,by rw [map_add,map_add,r,f,eval₂_add],j+d,?_,y.add t⟩
    rw [map_add,k,m,eval₂_add]
  | monomial n b =>
    rw [eval₂_monomial,eval₂_monomial]
    obtain ⟨v,w⟩:=g.constants _ (show D (G.law.ker.subtype b)=0 from b.property)
    obtain ⟨z,u,o⟩:=g.coord
    refine ⟨v*0^n,by rw [map_mul,map_pow,map_zero,map_mul,map_pow,map_zero,w],
      P.i v*z^n,?_,(P.const _).mul (o.pow n)⟩
    rw [map_mul,w,map_pow,u]

lemma Link.read (g : Link G P i₀) (h : at0 G x (i₀ (P.i a₀))) : Lift i₀ P x a₀ := by
  obtain ⟨q,b,t,n,k⟩:=h
  obtain ⟨v,u,w,z,y⟩:=g.eval t
  obtain ⟨β,b₁,j,e,j₁⟩:=g.eval k
  have m:β=a₀*v:=by
    apply P.i.injective
    apply i₀.injective
    rw [b₁,map_mul,map_mul,u]
  subst β
  have a₁:v≠0:=fun f=>n (by rw [←u,f,map_zero,map_zero])
  have a₂:q≠0:=by rw [←z]; exact (_root_.map_ne_zero i₀).mpr (y.ne a₁)
  refine ⟨j/w,by rw [map_div₀,e,z,mul_div_cancel_right₀ _ a₂],?_⟩
  simpa only [mul_div_cancel_right₀ _ a₁] using j₁.div y a₁

end
end Three.SpaceLift
