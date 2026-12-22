import ExitWavePolynomial

/-! The contribution of the derivative has no term of order one. -/
namespace Three.ExitWave
noncomputable section
open RealPhase ExitAlphabet ExitFour MvPolynomial
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L : Observe}


lemma neg (ε : Edge → ℝ) (v : Expr) : pulse ε (-v)= -pulse ε v := by
  have h:=(rule ε).add (-v) v
  rw [neg_add_cancel,(rule ε).zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem one (p : ListData) (ε : Edge → ℝ) (L : Observe) :
    pulse ε (first p L) = tri (fun j=>ε j*L (p.a j)) := by
  simp [first,tri,(rule ε).add,(rule ε).mul,pulse_X,pulse_C,start_X,start_C,nextAt,lead]

theorem two (p : ListData) (ε : Edge → ℝ) (L : Observe) :
    pulse ε (second p L) =
      -(tri (fun i=>(1-ε i)*tri (fun j=>ε j*L (p.d i (p.a j))))) := by
  simp [second,tri,neg,(rule ε).add,(rule ε).mul,pulse_X,start_X,one,lead,nextAt]

end
end Three.ExitWave
