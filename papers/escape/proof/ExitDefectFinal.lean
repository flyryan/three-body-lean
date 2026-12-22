import ExitDefectHeight

/-! A necessary defect in the third-order observations of a finite-velocity family. -/
namespace Three.ExitDefect
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane Set ExitEntry ExitSpeed RealPhase.Data ExitWave ExitNormal RealPhase.Data.Frame
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h u : Params → Track} {F G : XY → ℝ} {X Y : XY → Point} {P : Phase}
  {I : Set ℝ} {z : ℝ → State} {p u₁ : ℝ → Triple} {w : Triple} {S : Set Snapshot}
  {d E : ℝ} {ℓ : V ℝ}


def bad (m : Data) (r : State) :=
  ∃ (v b : Point) (g d : ℝ) (H : Track), Scalene v ∧ Scales m g d 1 ∧ 0<g ∧
    Sol m g v b H ∧ run m g v b H 1 d 1 0=r ∧ ExitTransverse.cut v b≠0 ∧
    (∃ h, TailChart.Branch m v (offset m v 1) h) ∧
    ∀ h, TailChart.Branch m v (offset m v 1) h → ¬rank m g v b h

theorem necessary (c : m.CartesianMotion I p u₁) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Scalene v)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (k : S ⊆ m.shell E ℓ) (prime : (cartEquations S).IsPrime)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S)
    (r : (p s,u₁ s)∈S) (f : finiteRates S) :
    ∀ᶠ t in atTop, bad m (relative (p t,u₁ t)) := by
  obtain ⟨n,z⟩:=ExitFlat.spatial c i j a l k prime o e r f
  filter_upwards [j,ExitSpeed.represented c.project j a l] with t w fit
  obtain ⟨v,b,g,d,H,u,x,y,t₀⟩:=fit
  refine ⟨v,b,g,d,H,u,x,positive x,y,t₀,?_,TailChart.solve m (ExitFlight.safe u m one_ne_zero),?_⟩
  · intro h
    obtain ⟨n,j,l⟩ := (ExitNormal.classified y x u.open_area).mpr (ExitTransverse.zero.mp h)
    rw [t₀] at l
    exact z t w n j ((ExitNormal.actual j).mp l)
  · intro h a₁ a₂
    exact high c w k n o e (o c i w r) f (chart c w u x y t₀ a₁ a₂)

end
end Three.ExitDefect
