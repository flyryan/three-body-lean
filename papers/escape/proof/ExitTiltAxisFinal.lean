import ExitTiltAxisNormal

/-! The two independent requirements on the signed normal components. -/
namespace Three.ExitTiltAxis
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D : Edge → ℝ}


theorem sum (p : Scalene v) (b : Point) : tri (axial v b)=0 := by
  have a:=ExitCycle.closed (ExitTransverse.cut v b)
  rw [funext (components p b),tri_lift] at a
  have w:=congrArg (fun u : V ℝ=>u ⋆₃ axis v) a
  simpa only [mul_dot,ExitSpinPlane.unit p,mul_one,zero_dot] using w

lemma cut_zero (p : Scalene v) (a : axial v b=0) : ExitTransverse.cut v b=0 := by
  have z (i : Edge) : edgeAt (ExitTransverse.cut v b) i=edgeAt 0 i := by
    have u:=components p b i
    rw [a,lift,Pi.zero_apply,zero_smul,cyc] at u
    rw [←direct_twice i (edgeAt (ExitTransverse.cut v b) i),u,map_zero]
    exact ((component i).map_zero).symm
  exact ExitMirror.edge_ext (z .x) (z .y)

theorem nontrivial (p : Scalene v) (a : ExitTransverse.cut v b≠0) : axial v b≠0 :=
  fun w=>a (cut_zero p w)

end
end Three.ExitTiltAxis
