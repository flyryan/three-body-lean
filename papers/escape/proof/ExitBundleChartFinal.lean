import ExitBundleChartForms

/-! A rank criterion using the two velocity coefficients on one outgoing motion. -/
namespace Three.ExitBundleChart
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse ExitSensor ExitBoundary ExitPaired
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}
  {ι : Type} {A B L : Observe} {M N : ι → Observe} {d : ℝ}


theorem chart [Fintype ι] (p : Sol m g v b H) (r : Scalene v) (e : 0<d) (n : g≠0)
    (u : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (k : ExitAlong.free (ExitBundle.readings m g v b (offset m v δ) h M N)) :
    ∃ a : Labels ι → Phase, ∀ f : MvPolynomial (Labels ι) ℝ,
      ExitClock.holds m g v b H d (MvPolynomial.eval₂Hom sc a f) → f=0 := by
  obtain ⟨A,B,w⟩:=exists_dual r m u
  obtain ⟨a,y⟩:=represent e m v (offset m v δ) g A B M N
  refine ⟨a,fun f l=>ExitBundle.transfer r u c w k f ?_⟩
  filter_upwards [ExitClock.yield_law p c n e l,eventually_gt_atTop (1:ℝ)] with s j h₂
  have near:=ExitFive.stable r c (regular_line r m u s) g b h₂
  filter_upwards [j,near] with t z x
  unfold ExitPaired.sample
  rw [←y _ _ x,←ExitResult.evaluate (z:=(d • (t⁻¹ • X m g v b (offset m v δ) h t s),
    Y m g v b (offset m v δ) h t s)) (PathForce.apart_smul e.ne' x.apart)]
  exact z

end
end Three.ExitBundleChart
