import ExitDriftSubtract

/-! A primitive in the original field for the longitudinal term. -/
namespace Three.ExitDrift
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates LineValue ExitTrace ExitHermite ExitQuartic ExitPair ExitGauge ExitPolar
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z r u v w : E} {i : K →+* E} {j : FieldOf K →+* E}
  {a b h c q m t : K}
  {X Y W A B n : K} [Algebra R E]
  {U V : K}


omit [CharZero E] in
lemma quotient (l : Law D) (o : r≠0) (f : D r*r=z) :
    made D ((D x*r^2-x*z)/r^3) := by
  refine ⟨x/r,?_⟩
  rw [div_eq_mul_inv,prodD l,LineResidue.inv l o,←f]
  field_simp
  ring

lemma exact_term (l : Law D) (t : D s=1) (a b h c q : E)
    (d₁ : D a=0) (d₂ : D b=0) (d₃ : D h=0) (d₄ : D c=0) (d₅ : D q=0)
    (z : r^2=size a b h s) (o : r≠0) : made D (timePart a b h c q s / r^3) := by
  have v := congrArg D z
  rw [sq,prodD l,ExitTrace.shift l t d₁ d₂ d₃] at v
  have r₀ : D r*r=drift a b h s := by
    apply mul_left_cancel₀ (by norm_num : (2:E)≠0)
    linear_combination v
  have u : D (crossTerm a b h c q s) = c*(s+(s+h))+q*(a-b) := by
    simp only [crossTerm,prodD l,l.add,l.sub,d₁,d₂,d₃,d₄,d₅,t]
    ring
  rw [timePart,←u,←z]
  exact quotient l o r₀

omit [CharZero K] in
theorem subtract (p : ExitGauge.Frame R i D s)
    (n : a≠0) (z : r^2=size (i a) (i b) (i h) s) (o : r≠0)
    (c q U V X Y W : K) :
    made D (binary (i a) (i b) (i h) (i c) (i q) (i U) (i V) (i X) (i Y) (i W) s/r^3 -
      numerator (i a) (i b) (i h) (i c) (i q) (i (V-U)) (i (X/a)) (i Y) (i W) s/r^3) := by
  rw [split _ _ _ _ _ _ _ _ _ _ _ ((_root_.map_ne_zero i).mpr n),
    map_sub,map_div₀,←sub_div,add_sub_cancel_left,mul_div_assoc]
  exact (exact_term p.law p.step _ _ _ _ _ (p.fix _) (p.fix _) (p.fix _) (p.fix _)
    (p.fix _) z o).mul p.law (p.fix _)

end
end Three.ExitDrift
