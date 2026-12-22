import ScaleFieldDegree

/-! A nonzero polynomial misses almost every point on each line from a nonzero value. -/
namespace Three.ScaleField
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set


open MvPolynomial

theorem univariate (a v : Point) (f : Three.Poly ℝ) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = eval (a+t • v) f := by
  induction f using MvPolynomial.induction_on with
  | C b => exact ⟨Polynomial.C b, fun t => by simp⟩
  | add f g hf hg =>
    obtain ⟨p,hp⟩ := hf
    obtain ⟨q,hq⟩ := hg
    exact ⟨p+q,fun t => by rw [Polynomial.eval_add,hp,hq,map_add]⟩
  | mul_X f i h =>
    obtain ⟨p,hp⟩ := h
    exact ⟨p * (Polynomial.C (a i)+Polynomial.X * Polynomial.C (v i)),fun t => by
      simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,
        hp,map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]⟩

theorem finite_roots {a : Point} {f : Three.Poly ℝ} (h : eval a f ≠ 0) (v : Point) :
    Set.Finite {t : ℝ | eval (a+t • v) f = 0} := by
  obtain ⟨p,d⟩ := univariate a v f
  have g : p ≠ 0 := by
    intro e
    apply h
    simpa only [e,Polynomial.eval_zero,zero_smul,add_zero] using (d 0).symm
  exact (Polynomial.finite_setOfPred_isRoot g).subset fun t j => (d t).trans j

end
end Three.ScaleField
