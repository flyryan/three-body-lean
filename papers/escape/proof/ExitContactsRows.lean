import ExitContactsProjection

/-! The remaining normalized dot products, areas, and two squared lengths. -/
namespace Three.ExitContacts
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {P : Diagram}


lemma relations {C Q M N L X Y T B H : ℝ} (l : L≠0) (t : T≠0)
    (u : C+M= -L) (a : Q+N=0)
    (s : T*H*L+(T-(-T))*Q=0) (k : T*C+(-T)*M+T*B*L=0)
    (x : X*L=C^2+Q^2) (y : Y*L=M^2+N^2) :
    C=L*(-(1+B)/2) ∧ Q=L*(-H/2) ∧ M=L*(-(1-B)/2) ∧ N=L*(H/2) ∧
    X=L*ExitTwin.I B H ∧ Y=L*ExitTwin.J B H := by
  have d : C=L*(-(1+B)/2) := by
    apply mul_left_cancel₀ t
    linear_combination k/2+T*u/2
  have q : Q=L*(-H/2) := by
    apply mul_left_cancel₀ t
    linear_combination s/2
  have m : M=L*(-(1-B)/2) := by linear_combination u-d
  have n : N=L*(H/2) := by linear_combination a-q
  rw [d,q] at x
  rw [m,n] at y
  refine ⟨d,q,m,n,?_,?_⟩
  · apply mul_right_cancel₀ l
    rw [x,ExitTwin.I]
    ring
  apply mul_right_cancel₀ l
  rw [y,ExitTwin.J]
  ring

lemma opposite {L T V H Q : ℝ} (p : H≠0) (l : L≠0)
    (z : H*L+(T-V)*Q=0) (r : T^2=V^2) : V= -T := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ r.symm with d|d
  · rw [d,sub_self,zero_mul,add_zero] at z
    exact (mul_ne_zero p l z).elim
  exact d

end
end Three.ExitContacts
