import ShearThree

/-! Localize the comparison graph only at denominators nonzero in the target. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {L : Type} [Field L] {G H : Subring (E × L)} {r s t : E × L}
  {φ : domain →+* E} {ψ : domain →+* L}


def fractions (G : Subring (E × L)) : Subring (E × L) where
  carrier := {u | ∃ v∈G, v.2≠0 ∧ u*v∈G}
  zero_mem' := ⟨1,G.one_mem,one_ne_zero,by simp⟩
  one_mem' := ⟨1,G.one_mem,one_ne_zero,by simp⟩
  neg_mem' := by
    rintro _ ⟨u,i,v,k⟩
    exact ⟨u,i,v,by rw [neg_mul];exact G.neg_mem k⟩
  mul_mem' := by
    rintro a b ⟨u,i,v,k⟩ ⟨w,j,z,l⟩
    exact ⟨u*w,G.mul_mem i j,mul_ne_zero v z,by rw [mul_mul_mul_comm];exact G.mul_mem k l⟩
  add_mem' := by
    rintro a b ⟨u,i,v,k⟩ ⟨w,j,z,l⟩
    refine ⟨u*w,G.mul_mem i j,mul_ne_zero v z,?_⟩
    rw [show (a+b)*(u*w)=a*u*w+b*w*u by ring]
    exact G.add_mem (G.mul_mem k j) (G.mul_mem l i)

lemma over : G ≤ fractions G :=
  fun _ i => ⟨1,G.one_mem,one_ne_zero,by rwa [mul_one]⟩

lemma quotient (s : sound G) : sound (fractions G) := by
  rintro a ⟨u,_,i,k⟩ z
  have w := s _ k (by change a.1*u.1=0;rw [z,zero_mul])
  exact (mul_eq_zero.mp w).resolve_right i

lemma reciprocals {t : Edge} (f : domain →+* (E × L)) (i : f (ρ t)∈G) :
    f (recip t)∈fractions G := by
  have w : f (recip t)*f (ρ t)=1 := by rw [←map_mul,mul_comm,ρ_recip,map_one]
  have v : (f (recip t)).2*(f (ρ t)).2=1 := congrArg Prod.snd w
  exact ⟨_,i,right_ne_zero_of_mul (by rw [v];exact one_ne_zero),by rw [w];exact G.one_mem⟩

end
end Three.Shear
