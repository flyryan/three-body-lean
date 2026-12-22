import ExitAngleRadius

/-! The derivative of the inverse impact is the stored transverse coefficient. -/
namespace Three.ExitAngle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


lemma beta_rate (p : Scalene v) (u : HasDerivAt X Y t) (a : liftSq v (X t) i ≠0) :
    HasDerivAt (fun r=>beta v (X r) i) (bend v (X t) i Y) t := by
  have h:=((lift_rate p u i).inv a).smul (impact_rate u v i)
  unfold beta
  convert! h using 1
  rw [delta_apply,beta]
  funext j
  simp only [Pi.inv_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma motion (p : Scalene v) (q : Point) (s : ℝ) (i : Edge) :
    center v (ExitLine.line s v q) i=s+center v q i ∧
    liftSq v (ExitLine.line s v q) i=liftSq v q i ∧
    size v (ExitLine.line s v q) i=radius v q s i ∧
    beta v (ExitLine.line s v q) i=beta v q i := by
  refine ⟨free_center p _ _ _,free_lift p _ _ _,rfl,?_⟩
  rw [beta,beta,unchanged p,free_lift p]

end
end Three.ExitAngle
