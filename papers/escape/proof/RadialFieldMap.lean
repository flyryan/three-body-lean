import RadialFlipFinal

/-! Pass a shifted clock and its reading through a field embedding. -/
namespace Three.RadialField
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm ExitLift LineAdjoin
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {s : E} {α γ H A B C : ℝ} {ι : ℝ →+* E}

variable {F : Type} [Field F] {η : ℝ →+* F} {y w : F}

omit [CharZero E] in
lemma pass (u : E →+* F) (e : u.comp ι=η) (a : u s=y) (b : u r=w)
    (α γ A B C : ℝ) (p : Expr) :
    u (body ι (s+ι α) (s+ι γ) r (ι A) (ι B) (ι C) p) =
      body η (y+η α) (y+η γ) w (η A) (η B) (η C) p := by
  have ee (x : ℝ) : u (ι x)=η x := DFunLike.congr_fun e x
  rw [RadialForm.push,e,map_add,map_add,a,b,ee,ee,ee,ee,ee]

omit [CharZero E] in
lemma quadratic (u : E →+* F) (e : u.comp ι=η) (a : u s=y) (b : u r=w) :
    r^2=normSq s (ι α) (ι H) ↔ w^2=normSq y (η α) (η H) := by
  have ee (x : ℝ) : u (ι x)=η x := DFunLike.congr_fun e x
  have q : u (r^2)=u (normSq s (ι α) (ι H)) ↔ r^2=normSq s (ι α) (ι H) := u.injective.eq_iff
  rw [←q]
  simp only [normSq,map_add,map_pow,ee,a,b]
end
end Three.RadialField
