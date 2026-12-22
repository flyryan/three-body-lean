import RightRadialSecond

/-! Specialize the radial rate at one and the shape coordinate at zero. -/
namespace Three.RightRadial
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit RightProject
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}

open Polynomial LineChart LinePolynomial ZPlane

lemma pair_one {i : K →+* E} {j : FieldOf K →+* E}
    (m : Param i s j) (h : ¬AlgebraicOver j r) :
    ∃ V : ValuationSubring E, (∀ a,i a∈V) ∧ s∈V.nonunits ∧ r-1∈V.nonunits := by
  let i₁ := (eval₂RingHom j r).comp (mapRingHom (put K))
  have f : Function.Injective (eval₂RingHom j r) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun p h₁=>by_contra fun e=>h ⟨p,e,h₁⟩
  have f₁ : Function.Injective i₁:=f.comp (Polynomial.map_injective _ (parameter K).inj)
  let g := (evalRingHom (0:K)).comp (evalRingHom (1:K[X]))
  obtain ⟨V,p,q⟩:=SpacePlace.along i₁ g f₁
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
    rw [←t,←map_one i₁,←map_sub]
    apply q
    simp [g]


theorem choice {j : FieldOf (LineFlex.constants G.law) →+* E}
    (m : Param (LineFlex.constants G.law).subtype s j) (h : ¬AlgebraicOver j r) :
    ∃ V : ValuationSubring E, Origin G V ∧ Read V r 1 := by
  obtain ⟨V,b,u,v⟩:=pair_one m h
  have k:=((Read.small V).mpr v).add (Read.one V)
  rw [sub_add_cancel,zero_add] at k
  exact ⟨V,⟨fun a d=>b ⟨a,d⟩,(Read.small V).mpr u⟩,k⟩
end
end Three.RightRadial
