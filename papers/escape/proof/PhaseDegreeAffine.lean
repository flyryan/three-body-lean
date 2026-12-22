import PhaseWholeFinal

/-! Restrict a multivariate test to an affine line without increasing the degree. -/
namespace Three.PhaseDegree
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {ι : Type} {f : ℝ→ι→ℝ} {P : MvPolynomial ι ℝ} {L : Finset ℝ}


open Polynomial

def Affine (f : ℝ→ι→ℝ) :=
  ∀ i, ∃ a b:ℝ, ∀ s, f s i=a+b*s

theorem restrict (p : MvPolynomial ι ℝ) (a : Affine f) :
    ∃ q : Polynomial ℝ, q.natDegree≤p.totalDegree ∧
      ∀ s, MvPolynomial.eval (f s) p=q.eval s := by
  choose u v h using a
  let g:ι→Polynomial ℝ:=fun i=>C (u i)+C (v i)*X
  have d:∀ i, (g i).natDegree≤1:=by
    intro i
    refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans ?_))
    · simp
    simp
  refine ⟨∑ m ∈ p.support,C (p.coeff m)*(∏ i ∈ m.support,g i ^ m i),?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro m hm
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans
      (MvPolynomial.le_totalDegree hm))
    intro i _
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (d i)).trans (Nat.mul_one _).le)
  intro s
  simp only [MvPolynomial.eval_eq,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_pow,g,
    eval_add,eval_X,h]

end
end Three.PhaseDegree
