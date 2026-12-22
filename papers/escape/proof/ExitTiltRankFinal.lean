import ExitTiltRankOrdered

/-! Every spatial offset has the required rank, with no chart or scale exceptions. -/
namespace Three.ExitTiltRank
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltRead
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}
  {h : Params → Track}


theorem rank (p : Scalene v) (d : g≠0)
    (c : TailChart.Branch m v (offset m v 1) h)
    (n : ExitTransverse.cut v b≠0) :
    ExitDefect.rank m g v b h := by
  obtain ⟨l,hl⟩:=ExitLine.distinct p m (one_ne_zero : (1:ℝ)≠0)
  have o : isolated l (center v (offset m v 1)):=fun i a=>hl i (Ne.symm a)
  have w : ∃ i j : Edge,i≠l ∧ j≠l ∧ j≠i := by
    cases l
    · exact ⟨.y,.z,by decide⟩
    · exact ⟨.z,.x,by decide⟩
    · exact ⟨.x,.y,by decide⟩
  obtain ⟨i,j,r,s,t⟩:=w
  exact ordered p d c n o r s t

end
end Three.ExitTiltRank
