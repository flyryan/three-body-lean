import ExitMixFinal

/-! An explicit derivative of the third velocity reading in the normal direction. -/
namespace Three.ExitVertical
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitTransverse 
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {i j : Edge} {Y : Point} {x y : V ℝ}


def value (m : Data) (v : Point) (g : ℝ) (x z : Point) :=
  ExitMix.mix m v g x (ExitImpulse.U m v g x) z (ExitNormalField.field m v g x z)

theorem derivative (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, HasDerivAt
      (fun t=>ExitTransverse.cut v (ExitThird.K m g v b (offset m v δ) h t))
      (value m v g (ExitLine.line s v (offset m v δ)) (ExitTransverse.cut v b)) s := by
  filter_upwards [ExitThird.derivative p d c g b,first_rate p d c g b,
    ExitProjected.rate p d c g b,eventually_gt_atTop (1:ℝ)] with s a j r e
  have t := (ExitTransverse.cut v).hasFDerivAt.comp_hasDerivAt s a
  have l := line_zero m v δ s
  rw [ExitThird.rhs,ExitIncrement.pair,j,X_zero,
    ExitMix.projection p (regular_line p m d s) l (ExitNormalField.pulse l m g)] at t
  simp only [ExitIncrement.variation,ExitTransverse.base p d c g b e,r] at t
  exact t

end
end Three.ExitVertical
