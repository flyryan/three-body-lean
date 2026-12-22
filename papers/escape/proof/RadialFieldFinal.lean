import RadialFieldClosed

/-! The two-place test is valid for every clock with a derivation. -/
namespace Three.RadialField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm ExitLift LineAdjoin
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {α γ H A B C : ℝ} {ι : ℝ →+* E}

theorem detects (clock : Clock ι D s)
    (o : α≠γ) (pos : 0<H) (q : r^2=normSq s (ι α) (ι H))
    (eq : D x=body ι (s+ι α) (s+ι γ) r (ι A) (ι B) (ι C) p)
    (h : OpenEmbed.Rel ι s x) : B=0 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨T,m,w⟩:=extend_rule i.injective (clock.law.post i)
  have d : ∀ z,T (i z)=i (D z):=w
  have ck : Clock (i.comp ι) T (i s):=
    ⟨m,by rw [d,clock.step,map_one],by intro a;rw [RingHom.comp_apply,d,clock.real,map_zero]⟩
  have q₁:=(quadratic (ι:=ι) (η:=i.comp ι) (s:=s) (r:=r) (α:=α) (H:=H) i rfl rfl rfl).mp q
  refine closed ck o pos q₁ (A:=A) (C:=C) (p:=p) ?_ (h.map i)
  rw [d,eq]
  exact pass i rfl rfl rfl α γ A B C p
end
end Three.RadialField
