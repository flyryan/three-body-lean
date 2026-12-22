import ExitLinkFinal

/-! Independence of the mixed products survives extension of constants. -/
namespace Three.ExitTwoTests
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial LineConjugates ExitTrace ExitLift ExitFour ExitAlphabet ExitHermite ExitExtra ExitPolar ExitUnits ExitTable ExitEven ExitIsolate ExitQuartic ExitIsolated ExitTwin ExitLink
variable {K E R : Type} [Field K] [Field E] [Field R] [CharZero K] [CharZero E]
  {D : E → E} {s x y z : E} {i : K →+* E} {j : FieldOf K →+* E}
  {l e f : Edge} {r : Edge → E} {k : ℝ →+* K}
  {P : Diagram} {X Y : Test ℝ}


def distinct (X Y : Test ℝ) (l e f : Edge) : Prop :=
  ∀ A B : ℝ,vanishes (join (RingHom.id ℝ) X Y A B) l e f → A=0 ∧ B=0

omit [CharZero K] in
lemma extend (k : ℝ →+* K) (d : distinct X Y l e f) (A B : K)
    (h : vanishes (join k X Y A B) l e f) : A=0 ∧ B=0 := by
  let _ : Algebra ℝ K:=k.toAlgebra
  have g (F : K →ₗ[ℝ] ℝ) : F A=0 ∧ F B=0 := by
    apply d
    have m (x : K) (y : ℝ) : F (x*k y)=F x*y := by
      rw [mul_comm,show k y*x=y • x from (Algebra.smul_def y x).symm,map_smul,
        smul_eq_mul,mul_comm]
    refine ⟨?_,?_,?_⟩
    · simpa only [join,map_add,m,map_zero,RingHom.id_apply] using congrArg F h.1
    · simpa only [join,map_add,m,map_zero,RingHom.id_apply] using congrArg F h.2.1
    · simpa only [join,map_add,m,map_zero,RingHom.id_apply] using congrArg F h.2.2
  constructor
  · by_contra n
    obtain ⟨F,z⟩:=Module.Projective.exists_dual_eq_one ℝ n
    exact one_ne_zero (z.symm.trans (g F).1)
  by_contra n
  obtain ⟨F,z⟩:=Module.Projective.exists_dual_eq_one ℝ n
  exact one_ne_zero (z.symm.trans (g F).2)

end
end Three.ExitTwoTests
