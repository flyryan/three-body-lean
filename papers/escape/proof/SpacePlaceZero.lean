import SpaceRowsFinal
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Realizing the two-variable specialization at zero inside any extension. -/
namespace Three.SpacePlace
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E}


lemma along {A : Type} [CommRing A] (i : A →+* E) (f : A →+* K) (h : Function.Injective i) :
    ∃ V : ValuationSubring E, (∀ a,i a∈V) ∧ ∀ a, f a=0 → i a∈V.nonunits := by
  let e : A ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun a b w=>h (congrArg (fun x:i.range=>x.val) w),RingHom.rangeRestrict_surjective i⟩
  let g:=f.comp e.symm.toRingHom
  obtain ⟨V,u,v⟩:=(RingHom.ker g).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top g)
  refine ⟨V,fun a=>u (show i a∈i.range from ⟨_,rfl⟩),?_⟩
  intro a n
  apply v
  refine ⟨e a,?_,rfl⟩
  change f (e.symm (e a))=0
  rwa [e.symm_apply_apply]

lemma pair_zero {i : K →+* E} {j : FieldOf K →+* E}
    (m : Param i s j) (h : ¬AlgebraicOver j r) :
    ∃ V : ValuationSubring E, (∀ a,i a∈V) ∧ s∈V.nonunits ∧ r∈V.nonunits := by
  let i₁ := (eval₂RingHom j r).comp (mapRingHom (put K))
  have f : Function.Injective (eval₂RingHom j r) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun p h₁=>by_contra fun e=>h ⟨p,e,h₁⟩
  have f₁ : Function.Injective i₁:=f.comp (Polynomial.map_injective _ (parameter K).inj)
  let g := (evalRingHom (0:K)).comp (evalRingHom (0:K[X]))
  obtain ⟨V,p,q⟩:=along i₁ g f₁
  have k (a : K[X]) : i₁ (C a)=j (put K a) := by
    change eval₂ j r ((C a).map (put K))=_
    rw [Polynomial.map_C,eval₂_C]
  refine ⟨V,fun a=>?_,?_,?_⟩
  · rw [←m.base a,scalar,RingHom.comp_apply,←k]
    exact p _
  · rw [←m.var,coordinate,←k]
    apply q
    simp [g]
  · have t : i₁ X=r:=by
      change eval₂ j r ((X:K[X][X]).map (put K))=_
      rw [Polynomial.map_X,eval₂_X]
    rw [←t]
    apply q
    simp [g]

end
end Three.SpacePlace
