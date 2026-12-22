import SpaceSlopeFinal

/-! Passing the rational chart to a larger differential field. -/
namespace Three.SpaceMap
noncomputable section
open Three RatioLocal SpaceRows Polynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {ι : E →+* K} {U : K → K} {C : SpaceRows.Row E}


lemma image (G : Clock D s) (u : Law U) (d : ∀ x,ι (D x)=U (ι x)) : Clock U (ι s) :=
  ⟨u, by rw [←d,G.moves], (map_ne_zero ι).mpr G.nz⟩

lemma poly (g : Clock U (ι s)) (d : ∀ x,ι (D x)=U (ι x)) (q : regular G x a) :
    at0 g (ι x) (ι a) := by
  obtain ⟨p,rfl,rfl⟩:=q
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    rw [eval₂_add,eval₂_add,map_add,map_add]
    exact h.add k
  | monomial n b =>
    rw [eval₂_monomial,eval₂_monomial,map_mul,map_mul,map_pow,map_pow,map_zero]
    have h:D (G.law.ker.subtype b)=0:=b.property
    exact (at0.const g (by rw [←d,h,map_zero])).mul ((at0.origin g).pow n)

lemma rational [CharZero K] (g : Clock U (ι s)) (d : ∀ x,ι (D x)=U (ι x)) (h : at0 G x a) :
    at0 g (ι x) (ι a) := by
  obtain ⟨q,b,t,n,k⟩:=h
  have p:=poly g d t
  have z:ι b≠0:=(map_ne_zero ι).mpr n
  have e:ι q≠0:=fun r=>z (p.zero r)
  have a₁:=(poly g d k).div p z
  rwa [map_mul,map_mul,mul_div_cancel_right₀ _ e,mul_div_cancel_right₀ _ z] at a₁

end
end Three.SpaceMap
