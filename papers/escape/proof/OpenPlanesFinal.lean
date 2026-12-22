import OpenPlanesMirror

/-! The displaced family retains the ordinary launch test in the plane and in space. -/
namespace Three.OpenPlanes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data RealPhase.Data.Frame PlaneGap OpenReading OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal ExitNormal ExitFamily
variable {v q b : Point} {m : Data} {n ℓ : V ℝ} {E g d s t : ℝ} {r : Snapshot}
  {H : Track} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple} {x w : Point} {Q Z : ℝ → Point} {h : Params → Track} {δ : ℝ}


theorem transfer {x y : State} (k : mode n x.1 x.2) (a : pole y.2 ≠ 0)
    (e : ∀ w : V ℝ, w≠0 → (lies w y ↔ lies w x)) : mode n y.1 y.2 := by
  by_cases j : n=0
  · subst n
    exact (spatial_iff a).mpr fun w t h => spatial k w t ((e w t).mp h)
  · exact (planar j).mpr ((e n j).mpr ((planar j).mp k))

theorem limit (c : TailChart.Branch m v q h) (g : ℝ) (b : Point) (u : 1<s) :
    Tendsto (fun t => Y m g v b q h t s) (𝓝 0) (𝓝 v) := by
  have a := tendsto_id.smul (ExitParameters.rate_an c g b u).continuousAt.tendsto
  rw [zero_smul] at a
  have y := a.const_add v
  rw [add_zero] at y
  simpa only [Y_eq,id_eq] using! y

theorem preserve (sc : Scales m g d 1) (p : Sol m g v b H)
    (w : Window v) (c : TailChart.Branch m v (offset m v δ) h) (u : 1<s)
    (k : mode n (run m g v b H 1 d 1 0).1 (run m g v b H 1 d 1 0).2) :
    ∀ᶠ t in towards, Apart (ExitClock.scaled m g v b (offset m v δ) h d s t).1 ∧
      mode n (ExitClock.scaled m g v b (offset m v δ) h d s t).1
        (ExitClock.scaled m g v b (offset m v δ) h d s t).2 := by
  have y := ((limit c g b u).eventually w.near).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  have a := (ExitFlight.solution_near c g b).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  filter_upwards [a,y,self_mem_nhdsWithin] with t f k₀ j
  exact ⟨safe sc j f u, transfer k k₀.area (fun _ hn => same sc p j f u hn)⟩

end
end Three.OpenPlanes
