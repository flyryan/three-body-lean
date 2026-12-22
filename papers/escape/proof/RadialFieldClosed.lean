import RadialFieldFinite

/-! The constant field may contain numbers beyond the initial real constants. -/
namespace Three.RadialField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm ExitLift LineAdjoin
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {α γ H A B C : ℝ} {ι : ℝ →+* E}

theorem closed [IsAlgClosed E] (clock : Clock ι D s)
    (o : α≠γ) (pos : 0<H) (q : r^2=normSq s (ι α) (ι H))
    (eq : D x=body ι (s+ι α) (s+ι γ) r (ι A) (ι B) (ι C) p)
    (h : OpenEmbed.Rel ι s x) : B=0 := by
  let K:=LineFlex.constants clock.law
  have : IsAlgClosed K:=LineGaps.closed clock.law
  let j : ℝ →+* K:=ι.codRestrict K clock.real
  obtain ⟨_,m⟩:=LinePlaces.variable_map (i:=K.subtype) clock.law clock.step (fun a=>a.property)
  exact field (k:=j) m clock.law clock.step (fun a=>a.property) o pos q
    (A:=A) (C:=C) (p:=p) eq (OpenEmbed.algebraic (k:=j) m h)
end
end Three.RadialField
