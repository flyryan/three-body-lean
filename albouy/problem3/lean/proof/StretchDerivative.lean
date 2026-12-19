import StretchSpan

/-! A polynomial that vanishes along the affine line through a state in its velocity direction passes the Cartesian tangency test. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
lemma directional (q v : Point) (p : R) :
    HasDerivAt (fun t : ℝ => eval (q+t • v) p) (eval q (derivVec (C ∘ v) p)) 0 := by
  have d : Law (derivVec (C ∘ v)) := deriv_law _
  have u (i : Idx) : HasDerivAt (fun t : ℝ => eval (q+t • v) (X i)) (v i) 0 := by
    simp only [eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (q i)
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [derivVec_C,map_zero,eval_C]
    exact hasDerivAt_const _ _
  | add p z a b =>
    simp only [map_add,d.add]
    exact a.add b
  | mul_X p i a =>
    simp only [prodD d,map_add,map_mul,derivVec_X,Function.comp_apply,eval_C]
    simpa only [zero_smul,add_zero] using a.fun_mul (u i)

lemma contact {p : R} (l : ∀ a : ℝ, eval (r.1.pair+a • r.2.pair) p=0) :
    Axial.linear p r=0 := by
  have w := directional r.1.pair r.2.pair p
  rw [show (fun a : ℝ => eval (r.1.pair+a • r.2.pair) p)=fun _ => 0 from funext l] at w
  have k := w.unique (hasDerivAt_const _ _)
  rw [derivVec,map_sum] at k
  apply Eq.trans _ k
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,Function.comp_apply,eval_C,mul_comm]

end
end Three.Stretch
