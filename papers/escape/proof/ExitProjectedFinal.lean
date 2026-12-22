import ExitProjectedLimit

/-! Pin the projected velocity response down by its derivative and terminal value. -/
namespace Three.ExitProjected
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


theorem zero (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, ExitTransverse.cut v (C m g v b (offset m v δ) h s)=0 := by
  refine ExitDecay.constant_tail _ ?_ (limit p d c g b)
  filter_upwards [change_rate p d c g b,first_rate p d c g b] with s a j
  have t := (ExitTransverse.cut v).hasFDerivAt.comp_hasDerivAt s a
  have l := line_zero m v δ s
  rw [integrand,j,X_zero,map_neg,ExitNormalField.vanishes l (regular_line p m d s)
    (ExitNormalField.pulse l m g),neg_zero] at t
  exact t

theorem rate (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, ExitTransverse.cut v (ExitIncrement.rate m g v b (offset m v δ) h s)=
      ExitNormalField.field m v g (ExitLine.line s v (offset m v δ)) (ExitTransverse.cut v b) := by
  filter_upwards [zero p d c g b,eventually_gt_atTop (1:ℝ)] with s z e
  exact sub_eq_zero.mp ((projected p d c g b e).symm.trans z)

end
end Three.ExitProjected
