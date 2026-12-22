import ExitResponseValueFinal

/-! Find the limiting value of the projected velocity response. -/
namespace Three.ExitProjected
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


lemma projected (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) (e : 1<s) :
    ExitTransverse.cut v (C m g v b (offset m v δ) h s)=
      ExitTransverse.cut v (ExitIncrement.rate m g v b (offset m v δ) h s) -
      ExitNormalField.field m v g (ExitLine.line s v (offset m v δ)) (ExitTransverse.cut v b) := by
  rw [ExitResponseValue.response p c (regular_line p m d s) g b e,map_sub,
    ExitNormalField.project (line_zero m v δ s) (regular_line p m d s),ExitTransverse.base p d c g b e]

lemma limit (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    Tendsto (fun s=>ExitTransverse.cut v (C m g v b (offset m v δ) h s)) atTop (𝓝 0) := by
  have a := ((ExitTransverse.cut v).continuous.tendsto 0).comp
    (ExitResponseValue.limit m g v b (offset m v δ) h)
  have k := a.sub (ExitNormalField.decay p m (offset m v δ) g (ExitTransverse.cut v b))
  rw [map_zero,sub_zero] at k
  apply k.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
  exact (projected p d c g b e).symm

end
end Three.ExitProjected
