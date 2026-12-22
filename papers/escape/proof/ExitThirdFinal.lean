import ExitThirdField

/-! The third velocity coefficient inherits its derivative on a late ray. -/
namespace Three.ExitThird
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitDifferential
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


theorem derivative (p : Scalene v) (d : δ ≠ 0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop,HasDerivAt (K m g v b (offset m v δ) h)
      (rhs m g v b (offset m v δ) h s) s := by
  apply ExitExchange.tail (D:=integrand3 m g v b (offset m v δ) h) (value p d c g b)
  · obtain ⟨a,k⟩ := eventually_atTop.mp (change_rate p d c g b)
    filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (1:ℝ)] with s w e
    have z : ∀ᶠ x in around s,a<x.2 := tendsto_snd.eventually (lt_mem_nhds w)
    filter_upwards [z,local_rate c p e (regular_line p m d s) g b] with x r t
    exact (t.sub (k _ r.le)).const_smul x.1⁻¹
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with s e
    exact ExitThird.joint c p e (regular_line p m d s) g b

end
end Three.ExitThird
