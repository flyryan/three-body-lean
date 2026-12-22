import ExitLogSector

/-! Normalize the three readings and clear the finite pole in a polynomial. -/
namespace Three.ExitLog
noncomputable section
open RealPhase (Point Data edgeAt edge_deriv)
open Filter Topology PathForce TailKernel TailChart TailFlight ExitPlane ExitVariation ExitFlight
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {h u : Params → Track} {F : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {X : ℝ × ℝ → Point}


lemma reading (a : AnalyticAt ℝ X 0) (j : Edge) :
    AnalyticAt ℝ (fun z=>ImpulseSieve.speed (X z) j) 0 := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun z=>edgeAt (X z) j i) 0 := by
    cases j
    · simp only [RealPhase.at_x]; exact coord a _
    · simp only [RealPhase.at_y]; exact coord a _
    · simp only [RealPhase.at_z,Pi.add_apply,RealPhase.at_x,RealPhase.at_y]
      exact (coord a _).add (coord a _)
  have b (i : Fin 3):=(h i).mul (h i)
  exact ((b 0).add (b 1)).add (b 2)

lemma cleared (a : AnalyticAt ℝ X 0) (f : MvPolynomial Edge ℝ) :
    ∃ F : ℝ × ℝ → ℝ, ∃ n : ℕ, AnalyticAt ℝ F 0 ∧ ∀ z : ℝ × ℝ,z.1≠0 →
      F z=z.1^n * MvPolynomial.eval (ExitVariation.scaled z.1 (X z)) f := by
  have c : AnalyticAt ℝ (fun z:ℝ×ℝ=>z.1) 0:=analyticAt_fst
  induction f using MvPolynomial.induction_on with
  | C x =>
    exact ⟨fun _=>x,0,analyticAt_const,fun _ _=>by rw [MvPolynomial.eval_C,pow_zero,one_mul]⟩
  | add f g p q =>
    obtain ⟨F,n,e,y⟩:=p
    obtain ⟨G,m,r,w⟩:=q
    refine ⟨_,n+m,((c.pow m).mul e).add ((c.pow n).mul r),?_⟩
    intro z u
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,y z u,w z u,pow_add,map_add]
    ring
  | mul_X f j p =>
    obtain ⟨F,n,e,y⟩:=p
    refine ⟨_,n+2,e.mul (reading a j),?_⟩
    intro z u
    simp only [Pi.mul_apply,y z u,map_mul,MvPolynomial.eval_X,ExitVariation.scaled,pow_add]
    field_simp

end
end Three.ExitLog
