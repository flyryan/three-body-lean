import RightSolveFinal

/-! Lift the actual quadratic remainder to the field containing the radial rate. -/
namespace Three.RightGerm
noncomputable section
open Three RatioLocal LineValue SpaceRows SpaceMap RightNear RightFit SpaceLift
variable {E F K : Type} [Field E] [Field F] [Field K] {P : LineValue.Point K F}
  {s x y r w a b c d e k h p q : E} {D H : E → E} {G : Clock D s} {X : Row E}
  {t z f g u v : F} {Y : Row F} {A B α β : K} {ι : F →+* E} {L : F → F}


structure Germ (P : LineValue.Point K F) (t f : F) (A : K) : Prop where
  value : Value P f A
  error : ∃ g∈P.S, f=P.i A+t^2*g

lemma any_read (l : Link G P ι) (q : at0 G x a) :
    ∃ y∈P.S, ι y=x := by
  obtain ⟨b,c,d,j,k⟩:=q
  obtain ⟨u,p,_⟩:=l.eval d
  obtain ⟨v,w,_⟩:=l.eval k
  have e:ι (P.i (v/u))=a:=by
    rw [map_div₀,map_div₀,w,p,mul_div_cancel_right₀ _ j]
  have g:=l.read (a₀:=v/u) (x:=x) (by rw [e];exact ⟨b,c,d,j,k⟩)
  obtain ⟨y,r,h⟩:=g
  exact ⟨y,h.reg,r⟩

lemma lift (l : Link G P ι) (q : Near G ((ι t)^2) x (ι (P.i A))) :
    ∃ y, ι y=x ∧ Germ P t y A := by
  obtain ⟨y,r,h⟩:=l.read q.value
  obtain ⟨b,c,k,f⟩:=q.remainder
  obtain ⟨g,m,u⟩:=any_read l k
  refine ⟨y,r,h,g,m,ι.injective ?_⟩
  rw [map_add,map_mul,map_pow,r,u,f]

end
end Three.RightGerm
