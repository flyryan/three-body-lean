import ExitResultEvaluation

/-! No polynomial relation on a single outgoing motion in its original phase ring. -/
namespace Three.ExitResult
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ExitWave ExitSensor
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {d : ℝ} {a : Label → Phase} {A B M N : Observe} {f : MvPolynomial Label ℝ}


lemma trip (p : Sol m g v b H) (r : Scalene v)
    (c : TailChart.Branch m v (offset m v δ) h)
    (w : matchesAt d m g v (offset m v δ) A B M N a)
    (e : 0<d) (n : g≠0) (u : δ≠0)
    (law : ExitClock.holds m g v b H d (MvPolynomial.eval₂Hom sc a f)) :
    ∀ᶠ s in atTop, ∀ᶠ t in 𝓝[>] (0:ℝ),
      MvPolynomial.eval (ExitSensor.sample m g v b (offset m v δ) h A B M N s t) f=0 := by
  filter_upwards [ExitClock.yield_law p c n e law,eventually_gt_atTop (1:ℝ)] with s h₁ h₂
  have near:=ExitFive.stable r c (ExitDirection.regular_line r m u s) g b h₂
  filter_upwards [h₁,near] with t z x
  exact (readings e w f (y:=ExitFamily.Y m g v b (offset m v δ) h t s) x).symm.trans z

theorem chart (p : Sol m g v b H) (r : Scalene v) (e : 0<d) (n : g≠0) (u : δ≠0) :
    ∃ (A B M N : Observe) (a : Label → Phase),
      Dual v (offset m v δ) A B ∧ matchesAt d m g v (offset m v δ) A B M N a ∧
      ∀ f : MvPolynomial Label ℝ, ExitClock.holds m g v b H d (MvPolynomial.eval₂Hom sc a f) →
        f=0 := by
  obtain ⟨h,c⟩:=TailChart.solve m (ExitFlight.safe r m u)
  obtain ⟨A,B,M,N,k,x⟩:=ExitFive.free r u c n b
  obtain ⟨a,w⟩:=ExitObservable.represent e m v (offset m v δ) g A B M N
  exact ⟨A,B,M,N,a,k,w,fun f l=>x f (trip p r c w e n u l)⟩

end
end Three.ExitResult
