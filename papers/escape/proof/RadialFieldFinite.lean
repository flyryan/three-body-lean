import RadialFieldMap

/-! Adjoin one radical and the putative algebraic primitive. -/
namespace Three.RadialField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm ExitLift LineAdjoin
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {α γ H A B C : ℝ} {ι : ℝ →+* E}

theorem field [IsAlgClosed K] [IsAlgClosed E] (m : Param i s j)
    (d : Law D) (t : D s=1) (f : ∀ z,D (i z)=0)
    (o : α≠γ) (pos : 0<H) (q : r^2=normSq s (i (k α)) (i (k H)))
    (eq : D x=body (i.comp k) (s+i (k α)) (s+i (k γ)) r
      (i (k A)) (i (k B)) (i (k C)) p)
    (alg : IsAlgebraic j.fieldRange x) : B=0 := by
  obtain ⟨S,dim,gal,hr,hx⟩:=ExitForce.both (ExitForce.radical m q) alg
  let : IsGalois j.fieldRange S:=IsGalois.mk
  obtain ⟨U,o₁,d₁,f₁,h⟩:=LineAdjoin.restrict S m d t f
  let ι := (localMap S).comp (scalar K)
  have g : (embedding S).comp ι=i := RingHom.ext (constant_eq S m)
  have g₁ : (embedding S).comp (ι.comp k)=i.comp k :=
    congrArg (fun e:K →+* E=>e.comp k) g
  let v : S:=⟨r,hr⟩
  have w : embedding S v=r:=rfl
  have q₁:=(quadratic (α:=α) (H:=H) (embedding S) g₁ (coordinate_eq S m) w).mpr q
  refine RadialFlip.finite (base S) (LineAdjoin.parameter S) o₁ d₁ f₁
    o pos q₁ (x:=⟨x,hx⟩) (A:=A) (C:=C) (p:=p) ?_
  apply (embedding S).injective
  exact ((h ⟨x,hx⟩).symm.trans eq).trans
    (pass (embedding S) g₁ (coordinate_eq S m) w α γ A B C p).symm
end
end Three.RadialField
