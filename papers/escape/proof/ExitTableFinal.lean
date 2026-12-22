import ExitTableLinear

/-! Changing constants commutes with the selected pair contributions. -/
namespace Three.ExitTable
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}


omit [CharZero E] [CharZero K] in
lemma entry_line (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (X Y : Test ℝ) (A B : K) (e f : Edge) :
    P.term k i s r (join k X Y A B) e f =
      i A*P.term (RingHom.id ℝ) (i.comp k) s r X e f+
      i B*P.term (RingHom.id ℝ) (i.comp k) s r Y e f := by
  rw [Diagram.term,mixed]
  simp only [join,Diagram.term,ExitUnits.term,RingHom.id_apply,Test.mix,
    RingHom.comp_apply,map_add,map_mul,map_div₀]
  rw [combine]
  ring

omit [CharZero E] [CharZero K] in
lemma total_line (P : Diagram) (k : ℝ →+* K) (i : K →+* E) (s : E)
    (r : Edge → E) (X Y : Test ℝ) (A B : K) (l e f : Edge) :
    P.pairs k i s r (join k X Y A B) l e f =
      i A*P.pairs (RingHom.id ℝ) (i.comp k) s r X l e f+
      i B*P.pairs (RingHom.id ℝ) (i.comp k) s r Y l e f := by
  simp only [Diagram.pairs,entry_line]
  ring

end
end Three.ExitTable
