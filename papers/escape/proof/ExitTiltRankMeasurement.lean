import ExitTiltReadFinal

/-! Identify the table with a single fixed pair of linear readings of the real variations. -/
namespace Three.ExitTiltRank
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltRead
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}
  {h : Params → Track}


theorem measure (p : Scalene v) (c : TailChart.Branch m v (offset m v 1) h)
    (b : Point) (g : ℝ) (n : tri B=0) (t : tri (planar m v (axial v b) B T)=0)
    (r : e≠l) (s : f≠l) (w : f≠e) :
    ExitAugment.Signal m g v b (offset m v 1) h
      ((ExitSpinWeights.chart m v g).read (ExitTiltTests.table v (axial v b) B T) l e f) := by
  refine ⟨probe m (planar m v (axial v b) B T),probe m (lift v B),?_⟩
  filter_upwards [ExitResponse.change_rate p one_ne_zero c g b,
    ExitFamily.first_rate p one_ne_zero c g b,ExitVertical.derivative p one_ne_zero c g b] with u i j k
  rw [ExitFamily.integrand,j,ExitFamily.X_zero] at i
  have d:=(ExitAngle.read i (probe m (planar m v (axial v b) B T))).add
    (ExitAngle.read k (probe m (lift v B)))
  rw [ExitTiltSum.reduce p (line_frame p m u) t n (components p b),
    ←total_eq p m g u (axial v b) B T r s w] at d
  exact d

end
end Three.ExitTiltRank
