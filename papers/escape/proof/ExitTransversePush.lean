import ExitThirdFinal

/-! Twice the orthogonal projection onto the normal of the limiting plane. -/
namespace Three.ExitTransverse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def cut (v : Point) : Point →L[ℝ] Point :=
  (LinearMap.id-ExitMirror.turn (pole v)).toContinuousLinearMap

lemma zero : cut v b=0 ↔ ExitMirror.turn (pole v) b=b := ExitOffset.normal_zero_iff

lemma first (v : Point) : cut v v=0 := ExitOffset.vanishes v

lemma force (m : Data) (v : Point) : cut v (A m v)=0 := ExitOffset.force_zero m v

lemma offset_zero (m : Data) (v : Point) (δ : ℝ) : cut v (offset m v δ)=0 := by
  rw [offset,map_smul,force,smul_zero]

lemma line_zero (m : Data) (v : Point) (δ s : ℝ) :
    cut v (ExitLine.line s v (offset m v δ))=0 := by
  rw [ExitLine.line,map_add,map_smul,first,offset_zero,smul_zero,zero_add]

lemma invariant (a : cut v q=0) (m : Data) :
    ExitMirror.reflect (pole v) (TailChart.drive m 0 v q)=TailChart.drive m 0 v q := by
  funext i
  ext r
  have e : view (ExitMirror.reflect (pole v) (TailChart.drive m 0 v q)) r =
      view (TailChart.drive m 0 v q) r := by
    rw [ExitMirror.read,drive_at,map_add,map_smul,map_smul,zero.mp a,ExitMirror.force,
      ExitNormal.fixed]
  exact congrFun e i

end
end Three.ExitTransverse
