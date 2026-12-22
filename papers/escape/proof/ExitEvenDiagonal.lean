import ExitEvenSign

/-! The diagonal product character is constant. -/
namespace Three.ExitEven
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}


def regular (P : Diagram) (X : Test ℝ) :=
  ∀ i, P.h i≠0 ∧ P.area i i=0 ∧ X.Z i i=2*P.dot i i*X.x i

omit [CharZero E] in
lemma diag (a c u x s r : E) (n : a≠0) (o : r≠0) (g : r^2=radius a s) :
    binary a a 0 c 0 u u x x (2*c*x/(a*a)) s/(r*r)^3 = 2*c*x/(a*a) := by
  apply (div_eq_iff (pow_ne_zero _ (mul_ne_zero o o))).mpr
  rw [←sq r,g,binary,size,ExitPair.crossTerm]
  simp only [radius]
  field_simp
  ring

omit [CharZero E] in
lemma same_edge {j : ℝ →+* E} (y : Roots j s r P.pos P.heights)
    (v : regular P X) (e : Edge) :
    P.term (RingHom.id ℝ) j s r X e e=j (base P X e e) := by
  obtain ⟨n,o,g⟩:=v e
  have sq : r e^2=radius (j (P.h e)) (s+j (P.pos e)):=square (k:=RingHom.id ℝ) (i:=j) y e
  simp only [base,Diagram.term,ExitUnits.term,Diagram.step,Test.mix,RingHom.id_apply,
    sub_self,map_zero,g,o,map_div₀,map_mul,map_ofNat]
  rw [diag _ _ _ _ _ _ ((_root_.map_ne_zero j).mpr n) (y.live e) sq]

end
end Three.ExitEven
