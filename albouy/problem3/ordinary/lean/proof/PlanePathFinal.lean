import PlanePathRead

/-! Every open patch of the positive radial branch is algebraically dense in the planar level. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


variable {f : Phase}

theorem one (a : compatible n ℓ) (A : Axes n)
    (u : f ∉ equationsOf (slice m h ℓ n)) :
    ∃ w : Coord, ready m h ℓ A w ∧ value m h ℓ A f w ≠ 0 := by
  obtain ⟨z,k⟩ := room m h a A
  obtain ⟨F,v,p⟩ := PlaneRead.projected a A u
  obtain ⟨w,y,b⟩ := mem_closure_iff_nhds.mp (dense_good v z) _ k
  exact ⟨w,y,p w b _ (lifted a y).1⟩

theorem detects (a : compatible n ℓ) {U : Set Coord} (o : U ∈ 𝓝 w)
    (b : ∀ u ∈ U, ready m h ℓ A u) (d : ∀ u ∈ U, value m h ℓ A f u = 0) :
    f ∈ equationsOf (slice m h ℓ n) := by
  by_contra e
  obtain ⟨F,v,p⟩ := PlaneRead.projected a A e
  obtain ⟨u,y,g⟩ := mem_closure_iff_nhds.mp (dense_good v w) _ o
  exact p u g _ (lifted a (b u y)).1 (d u y)

theorem branch (m : Data) (h : ℝ) (a : compatible n ℓ) (A : Axes n) :
    ∃ U : Set Coord, IsOpen U ∧ U.Nonempty ∧
      (∀ w ∈ U, lift m h ℓ A w (flight m h ℓ A w) ∧ value m h ℓ A radialY w > 0) ∧
      (∀ f : Phase, ContinuousOn (value m h ℓ A f) U) ∧
      ∀ f : Phase, ∀ V ⊆ U, IsOpen V → V.Nonempty →
        (∀ w ∈ V, value m h ℓ A f w = 0) → f ∈ equationsOf (slice m h ℓ n) := by
  obtain ⟨z,k⟩ := room m h a A
  refine ⟨{w | ready m h ℓ A w},isOpen_iff_mem_nhds.mpr (fun _ t => near t),
    ⟨z,mem_of_mem_nhds k⟩,fun _ i => lifted a i,fun f _ i =>
      (continuous i f).continuousWithinAt,?_⟩
  rintro f V j v ⟨w,d⟩ y
  exact detects a (v.mem_nhds d) (fun _ i => j i) y

end
end Three.PlanePath
