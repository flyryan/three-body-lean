import ExitIsolateFinal

/-! Separateness over the reals and under extension of constants. -/
namespace Three.ExitIsolated
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E] [IsAlgClosed K]
  {A B : K}
  {Z : Test K}


def different (P : Diagram) (e f : Edge) :=
  P.pos e≠P.pos f ∨ P.heights e≠P.heights f

def tied (P : Diagram) (e f : Edge) :=
  P.pos e=P.pos f ∧ P.h f= -P.h e

lemma diff_height {a b h : ℝ} (r : a≠0) (t : b≠0)
    (m : h≠0 ∨ a^2≠b^2) : sep a b h := by
  refine ⟨r,t,mul_ne_zero ?_ ?_⟩
  · intro d
    have u : h=0:=by nlinarith [sq_nonneg (a-b)]
    have y : a=b:=by nlinarith
    exact m.elim (· u) (fun k=>k (by rw [y]))
  intro d
  have u : h=0:=by nlinarith [sq_nonneg (a+b)]
  have y : a= -b:=by nlinarith
  exact m.elim (· u) (fun k=>k (by rw [y,neg_sq]))

omit [CharZero K] [IsAlgClosed K] in
lemma extend_sep (k : ℝ →+* K) {a b h : ℝ} (z : sep a b h) :
    sep (k a) (k b) (k h) := by
  refine ⟨(map_ne_zero k).mpr z.1,(map_ne_zero k).mpr z.2.1,?_⟩
  simpa only [map_mul,map_add,map_sub,map_pow] using (map_ne_zero k).mpr z.2.2

omit [CharZero K] [IsAlgClosed K] in
lemma units (k : ℝ →+* K) (a : ∀ m,P.h m≠0)
    (d : different P e f ∨ tied P e f) :
    sep (k (P.h e)) (k (P.h f)) (k (P.step e f)) ∨
      (k (P.h f)= -k (P.h e) ∧ k (P.step e f)=0 ∧ k (P.h e)≠0) := by
  rcases d with (y|y)|⟨v,w⟩
  · exact Or.inl (extend_sep k (diff_height (a e) (a f)
      (Or.inl (sub_ne_zero.mpr (Ne.symm y)))))
  · exact Or.inl (extend_sep k (diff_height (a e) (a f) (Or.inr y)))
  exact Or.inr ⟨by rw [w,map_neg],by rw [Diagram.step,v,sub_self,map_zero],
    (map_ne_zero k).mpr (a e)⟩

end
end Three.ExitIsolated
