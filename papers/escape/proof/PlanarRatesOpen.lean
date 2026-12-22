import PlanarRatesRead

/-! The whole joint level and each compatible planar level have two freely varying readings. -/
namespace Three.PlanarRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot} {S T : Set Snapshot} {f : R}


theorem full (m : Data) (h : ℝ) (ℓ : V ℝ) : wide m (m.shell h ℓ) := by
  intro f u
  by_contra! e
  obtain ⟨w,g⟩ := RealFibre.exists_room m h ℓ
  apply u
  have t : f = 0 := by
    apply RealFibre.on_open f w _ ((RealFibre.open_room m h ℓ).mem_nhds g)
    intro z b
    by_contra r
    have v : eval (m.body (pack (edgeAt z .x) (edgeAt z .y))).pair f ≠ 0 := by
      have k : pack (edgeAt z .x) (edgeAt z .y) = z := by
        funext i
        rcases i with i|i
        · exact at_x z i
        exact at_y z i
      rw [m.body_pair,k]
      exact r
    exact e _ v (nearby_pair b fun _ _ i => (PlanePath.selected i).1.shell)
  rw [t]
  exact Ideal.zero_mem _

theorem sheet (m : Data) (h : ℝ) (a : compatible n ℓ) : wide m (slice m h ℓ n) := by
  intro f u
  have v : ∀ z ∈ slice m h ℓ n, m.Valid z := fun _ y => y.1.1
  rw [Tilt.proj_eq v] at u
  obtain ⟨A⟩ := Frame.axes n
  obtain ⟨w,y,g⟩ := PlanePath.one (m:=m) (h:=h) (f:=embedQ f) a A u
  have k := (PlanePath.lifted a y).1.1
  rw [PlanePath.value,applyQ k.1.1] at g
  refine ⟨_,g,nearby_pair y ?_⟩
  exact fun _ _ b => PlaneRead.place a (PlanePath.selected b).1 (lin_l A _ _) (lin_l A _ _)

end
end Three.PlanarRates
