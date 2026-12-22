import NormalRestFinal

/-! The angular observation has the required shape on the late ray. -/
namespace Three.NormalLimit
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive NormalPole
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

theorem expression (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (q₀ : Shape v q l k) (g : ℝ) (b : Point) :
    ∃ p : RadialForm.Expr, ∀ᶠ s in atTop,
      result m v (ExitLine.line s v q) b g =
        RadialRay.expression (center v q .x) (center v q .z)
          (NormalPole.one m v b g) (three m v b g) (four m v b g)
          (fun s=>radius v q s .x) p s := by
  obtain ⟨p,u⟩:=NormalRest.rest w q m b l k g
  dsimp only at u
  refine ⟨p,?_⟩
  filter_upwards [OpenHeights.ahead w.apart q] with s a
  rw [reading e w h (q₀.shift s) a g b,u s,NormalPole.denom,
    OpenDirection.along w.apart,OpenDirection.along w.apart]
  rfl

theorem derivative (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (j : FlightLevel.projected v b) (l : FlightTest.law m v b g δ) :
    OpenTest.primitive (fun s=>result m v (ExitLine.line s v (offset m v δ)) b g) := by
  obtain ⟨f,⟨Y,d,P,n,u⟩,y⟩:=l
  refine ⟨Y,?_,P,n,u⟩
  filter_upwards [d,y,OpenHeights.ahead w.apart (offset m v δ)] with s c r a
  have z:=r.unique (measured e w h j a ((NormalChart.initial e h δ).shift s) g)
  exact z ▸ c
end
end Three.NormalLimit
