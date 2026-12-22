import RadialExactFinal

/-! Evaluate a simple Laurent coefficient over the radial edge. -/
namespace Three.RadialPlace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm RadialExact
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {A B C : K}

def residue (u v A B : K) := A/(v*(v+u)^2)+B/(2*v^3)

omit [CharZero E] in
lemma coefficient (m : Data P (logD D z) z)
    (t : Value P T u) (w : Value P r v) (n : v≠0) (g : v+u≠0)
    (k : ℝ →+* K) (A B : K) (p : Expr) :
    Value P (z*simple (P.i.comp k) T z r (P.i A) (P.i B) p)
      (residue u v A B) := by
  have h := small_product m.vanish (regular t w n g k p)
  have l : Value P (2:E) (2:K) := by simpa using P.nat 2
  have d := ((P.const A).div (w.mul ((w.add t).pow 2))
    (mul_ne_zero n (pow_ne_zero 2 g))).add
    ((P.const B).div (l.mul (w.pow 3)) (mul_ne_zero two_ne_zero (pow_ne_zero 3 n)))
  rw [RadialExact.simple,mul_add,mul_div_cancel₀ _ m.nz]
  simpa only [zero_add,residue] using h.add d

theorem necessary (m : Data P (logD D z) z)
    (l : Law D) (d : D T=1) (e : D z=1) (f : ∀ j,D (P.i j)=0)
    (q : r^2=T^2+P.i c) (t : Value P T u) (w : Value P r v)
    (n : v≠0) (g : v+u≠0)
    (y : D x=body (P.i.comp k) T z r (P.i A) (P.i B) (P.i C) p) :
    residue u v A B=0 := by
  obtain ⟨j,h⟩ := RadialExact.reduce l d e q (f c) (w.ne n) ((w.add t).ne g) m.nz
    (f B) (f C) y
  have a := coefficient m t w n g k A B p
  rw [←h,←logD] at a
  exact a.unique (m.quiet.small _ (m.detect a.reg))
end
end Three.RadialPlace
