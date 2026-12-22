import ExitSpinPlaneHeights

/-! Cancellation of the normalized contributions on the three cyclic edges. -/
namespace Three.ExitSpinPlane
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


lemma sum_rot (v : Point) (a : e≠l) (b : f≠l) (c : f≠e) :
    J v e+J v f+J v l=0 := by
  rw [J,J,J,←cross_sum,←cross_sum,sum_cyc v a b c,cross_zero]

lemma gram (v : Point) (a : e≠l) (b : f≠l) (c : f≠e) :
    dot v e l+dot v f l= -speed v l ∧ area v e l+area v f l=0 := by
  have r:=sum_cyc v a b c
  have s:=sum_rot v a b c
  constructor
  · rw [dot,dot,←add_dot,eq_neg_of_add_eq_zero_left r,←neg_one_smul ℝ,mul_dot,
      ExitCycle.norm,neg_one_mul]
  rw [area,area,←add_dot,eq_neg_of_add_eq_zero_left s,←neg_one_smul ℝ,mul_dot,
    J,cross_dot_r,mul_zero]

lemma alt_sum (p : Scalene v) (m : Data) (a : e≠l) (b : f≠l) (c : f≠e) :
    let q:=offset m v 1
    (center v q e • cyc v e+alt m v e • J v e) +
    (center v q f • cyc v f+alt m v f • J v f) +
    (center v q l • cyc v l+alt m v l • J v l)=0 := by
  simpa only [decomposition p m] using sum_cyc (offset m v 1) a b c

end
end Three.ExitSpinPlane
