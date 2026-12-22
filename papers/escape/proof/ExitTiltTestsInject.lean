import ExitTiltTestsRows

/-! A single nonzero displacement suffices for injectivity. -/
namespace Three.ExitTiltTests
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma cases3 (a : e≠l) (b : f≠l) (c : f≠e) (i : Edge) : i=e ∨ i=f ∨ i=l := by
  cases e <;> cases f <;> cases l <;> first | contradiction | cases i <;> simp

lemma full (a : e≠l) (b : f≠l) (c : f≠e) (r : tri A=0) (t : tri B=0)
    (u : mix A B e f=0) (v : mix A B e l=0) (w : mix A B f l=0) :
    ∀ i j,mix A B i j=0 := by
  have sub {l e f : Edge} (a : e≠l) (b : f≠l) (c : f≠e)
      (m : mix A B e f=0) (n : mix A B e l=0) : mix A B e e=0 := by
    have y:=row a b c r t
    rw [m,n] at y
    rw [mix]
    linear_combination y
  have u':= (comm A B f e).trans u
  have v':= (comm A B l e).trans v
  have w':= (comm A B l f).trans w
  have he:=sub a b c u v
  have hf:=sub b a c.symm u' w
  have hl:=sub b.symm c.symm a v' w'
  intro i j
  rcases cases3 a b c i with rfl|rfl|rfl <;>
    rcases cases3 a b c j with rfl|rfl|rfl <;> assumption

lemma inject (n : A≠0) (h : ∀ i j,mix A B i j=0) : B=0 := by
  have ex : ∃ i,A i≠0 := by
    by_contra! w
    exact n (funext w)
  obtain ⟨i,k⟩:=ex
  have q : B i=0 := by
    have y:=h i i
    rw [mix,←two_mul] at y
    exact (mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_left two_ne_zero)).resolve_left k
  funext j
  have y:=h i j
  rw [mix,q,mul_zero,add_zero] at y
  exact (mul_eq_zero.mp y).resolve_left k

end
end Three.ExitTiltTests
