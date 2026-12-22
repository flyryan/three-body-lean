import RadialPlaceFinal

/-! Conjugating the primitive reverses the nonradial square root. -/
namespace Three.RadialFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm RadialPlace
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E] {α γ H A B C : ℝ}

theorem other [IsAlgClosed K] (base : Base R j) (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (o : α≠γ) (pos : 0<H) (q : r^2=normSq s (i (k α)) (i (k H)))
    (nz : s+i (k γ)≠0)
    (eq : D x=body (i.comp k) (s+i (k α)) (s+i (k γ)) r
      (i (k A)) (i (k B)) (i (k C)) p) :
    ∃ y, D y=body (i.comp k) (s+i (k α)) (s+i (k γ)) (-r)
      (i (k A)) (i (k B)) (i (k C)) p := by
  have e : (s+i (k γ))^2=normSq s (i (k γ)) (i (k 0)) := by
    simp only [normSq,map_zero,add_zero]
  obtain ⟨σ,u⟩:=ExitFlip.flip base m (ExitFlip.separate k pos (.inl o)) q e nz
  let U : E →+* E := σ.toRingHom
  have v : U s=s:=base.fixed σ ⟨_,m.var⟩
  have w (a : K) : U (i a)=i a:=base.fixed σ ⟨_,m.base a⟩
  have a₀ : U.comp (i.comp k) = i.comp k := RingHom.ext (fun a => w (k a))
  change U (r/(s+i (k γ)))= _ at u
  rw [map_div₀,map_add,v,w,←neg_div,div_left_inj₀ nz] at u
  refine ⟨σ x,?_⟩
  rw [←LineConjugates.commute base m d t f σ x,eq]
  change U _ = _
  rw [RadialForm.push,a₀,map_add,map_add,v,w,w,u,w,w,w]
end
end Three.RadialFlip
