import ExitViewCoefficients

/-! Two selected response columns and one impulse give full rank. -/
namespace Three.ExitView
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L M N : Observe} {u e f : Edge}


theorem rank (r : l≠e) (t : l≠f) (y : e≠f)
    (a : L (p.a l)≠0) (b : picks p l M) (c : total p l M ≠0)
    (d : picks p e N) (z : N (p.d e (p.a f)) ≠0) :
    spans l (test p L M N) := by
  intro w h
  have v:=eliminate (w 0) (w 1) (w 2) _ (L (p.a e)+L (p.a f)) _
    (N (p.d e (p.a l))) _ a c z
  have k : w 0=0 ∧ w 1=0 ∧ w 2=0 := by
    apply v
    intro g h' u v'
    have m:=h g h' u v'
    simp only [Fin.sum_univ_succ,test,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero] at m
    rw [ExitWave.one,b.row,d.row,
      sample (fun i=>L (p.a i)) r t y,
      sample (fun i=>M (p.d l (p.a i))) r t y,
      sample (fun i=>N (p.d e (p.a i))) r t y] at m
    rw [total,tri_order _ r t y]
    simpa [masks,b.2,d.2,r.symm,add_assoc] using m
  intro i
  fin_cases i
  · exact k.1
  · exact k.2.1
  · exact k.2.2

end
end Three.ExitView
