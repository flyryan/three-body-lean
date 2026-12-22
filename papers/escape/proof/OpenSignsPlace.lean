import OpenMasksFinal

/-! The rational radius has value one at infinity after division by the clock. -/
namespace Three.OpenSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour OpenMasks
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}
  {P : LineValue.Point K E} {R : Type} [Field R] [Algebra R E]
  [FiniteDimensional R E] [IsGalois R E]


omit [CharZero K] [CharZero E] in
lemma diagonal (n : s ≠ 0) (z : Value P s⁻¹ 0) (c : K) :
    Value P ((s+P.i c)/s) 1 := by
  rw [add_div,div_self n,div_eq_mul_inv]
  simpa using (P.const 1).add ((P.const c).mul z)

omit [CharZero K] [CharZero E] in
lemma signed (n : s ≠ 0) (z : Value P s⁻¹ 0) {g h : ℝ}
    (y : ∀ e, Value P (r e/s) (k (masks .x g h e))) (a : Edge → ℝ) (e : Edge) :
    Value P (liftR (P.i.comp k) s r a e/s) (k (signs g h e)) := by
  by_cases u : e=.z
  · simp only [liftR,u,signs,ite_true,RingHom.comp_apply,map_one]
    exact diagonal n z _
  simpa only [liftR,signs,ite_eq_right u] using y e

theorem vanish (d : Law D) (t : D s=1) (f : ∀ w,D (P.i w)=0)
    (n : s ≠ 0) (z : LineTame.Data P (logD (reverseD D s) s⁻¹) s⁻¹)
    (q : Roots (P.i.comp k) s r (dup a) (dup b))
    {g h : ℝ} (v : g^2=1) (w : h^2=1)
    (y : ∀ e,Value P (r e/s) (k (masks .x g h e)))
    (eq : D x=run (P.i.comp k) s (liftR (P.i.comp k) s r a) a p) :
    pulse (signs g h) p=0 := by
  have H := coefficient (i:=k) (a:=a) (b:=radial b) n z.vanish
    (squares q) (signed n z.vanish y a) (signs_sq v w) p
  rw [←eq] at H
  exact (map_eq_zero_iff _ k.injective).mp (ExitSeries.obstruction d t f n z H)

end
end Three.OpenSigns
