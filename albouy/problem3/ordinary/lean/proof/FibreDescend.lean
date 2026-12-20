import FibreHull

/-! Arbitrary infinitesimal changes in the ambient field descend
to the field of positions when their prescribed values lie there. -/
namespace Three.RealPhase.Fibre
noncomputable section
open ZPlane
variable {E : Type} [Field E] [CharZero E] {P : Body E} {B : Subfield E}
  {Z : E → E}

structure Parametric (P : Body E) (B : Subfield E) : Prop extends
    P.Shape, P.Constants B.toSubring where
  nr : ∀ i, P.ρ i≠0
  free : ∀ a b c d : E, ∃ Z, Law Z ∧ (∀ z∈B, Z z=0) ∧
    Z P.x=a ∧ Z P.r=b ∧ Z P.y=c ∧ Z P.d=d

namespace Parametric
variable (M : Parametric P B)
include M

lemma restrict (z : Law Z) (g : ∀ a∈B, Z a=0)
    (x : Z P.x∈hull P B) (r : Z P.r∈hull P B)
    (y : Z P.y∈hull P B) (t : Z P.d∈hull P B) :
    ∀ a : hull P B, Z (a:E)∈hull P B := by
  let Q := reduced M.toConstants
  let L := (hull P B).toSubring
  let ψ := (hull P B).subtype
  let d : Rule ψ (Z ∘ ψ) := z.pre ψ
  have s (a) : ψ a∈L := a.property
  let T := bounded d L s
  have ins : Q.Inside (enter P B).range T := by
    refine ⟨?_,x,r,y,t,bounded.field d L s⟩
    rintro _ ⟨a,rfl⟩
    change Z (a:E)∈L
    rw [g _ a.property];exact L.zero_mem
  apply hull_generate M.toConstants T ins
  intro i
  have n : Q.ρ i≠0 := fun e => M.nr i (congrArg Subtype.val e)
  apply bounded.root d L s _ n
  have a := ins.sub ((reduced_constants M.toConstants).a i)
  have b := ins.sub ((reduced_constants M.toConstants).b i)
  change Q.q i∈T
  rw [(reduced_shape M.toConstants M.toShape).sq]
  exact T.mul_mem (T.add_mem (T.mul_mem a ins.x) (T.mul_mem b ins.r))
    (T.add_mem (T.mul_mem a ins.y) (T.mul_mem b ins.d))

theorem model : (reduced M.toConstants).Model (enter P B).range := by
  refine ⟨reduced_shape _ M.toShape,reduced_constants _,hull_generate _,?_⟩
  intro a b c d
  obtain ⟨Z,z,f,x,r,y,t⟩ := M.free a b c d
  have u := M.restrict z f (by rw [x];exact a.property) (by rw [r];exact b.property)
    (by rw [y];exact c.property) (by rw [t];exact d.property)
  let ψ := (hull P B).subtype
  obtain ⟨D,e,h⟩ := pull_law ψ.injective z (by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨_,u v⟩,rfl⟩)
  refine ⟨D,e,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    apply ψ.injective
    rw [h,map_zero];exact f _ v.property
  · apply ψ.injective;rw [h];exact x
  · apply ψ.injective;rw [h];exact r
  · apply ψ.injective;rw [h];exact y
  · apply ψ.injective;rw [h];exact t

lemma fixed (z : Law Z) :
    (∀ a : hull P B, Z (a:E)=0) ↔ (∀ a∈B, Z a=0) ∧
    Z P.x=0 ∧ Z P.r=0 ∧ Z P.y=0 ∧ Z P.d=0 := by
  refine ⟨fun h => ⟨fun a u => h ⟨a,hull_base P B u⟩,h ⟨_,hull_x P B⟩,
    h ⟨_,hull_r P B⟩,h ⟨_,hull_y P B⟩,h ⟨_,hull_d P B⟩⟩,?_⟩
  rintro ⟨g,x,r,y,t⟩
  let ψ := (hull P B).subtype
  let d : Rule ψ (Z ∘ ψ) := z.pre ψ
  apply hull_generate M.toConstants d.ker
    ⟨?_,x,r,y,t,d.field⟩
  · intro i
    apply d.root
    · change Z (P.ρ i*P.ρ i)=0
      rw [←Body.q,M.sq]
      simp only [Body.ξ,Body.η,z.add,prodD z,g _ (M.a i),g _ (M.b i),x,r,y,t,
        zero_mul,mul_zero,zero_add]
    · exact mul_ne_zero (fun e => M.nr i (congrArg Subtype.val e))
        (fun e => M.nr i (congrArg Subtype.val e))
  · rintro _ ⟨v,rfl⟩
    exact g _ v.property
end Parametric

end
end Three.RealPhase.Fibre
