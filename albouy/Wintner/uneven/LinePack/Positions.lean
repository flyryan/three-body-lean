module

public import LinePack.Ratios
public import LinePack.Sort

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

theorem ordered (s : Separate m I q v u) (w : FreeRatios m)
    (r : InOrder u x y) (h : 2<x) (k : x<y)
    (flat : ∀ᶠ t in atTop,leanOn (q t)) : Plane I q := by
  apply fixed_of_chart s r h k flat (w.different (s.run.mass _))
  intro l g
  have j := g.centrality h k
  rw [mass_zero (s.run.mass 0)] at j
  exact j.chart (w.normal (s.run.mass _))

/-- No ordering hypothesis on the limiting velocities. The masses are
effective masses (the product of gravity and mass). -/
theorem independent (s : Separate m I q v u) (w : FreeRatios m) (h : Straight u)
    (flat : ∀ᶠ t in atTop,leanOn (q t)) : Plane I q := by
  obtain ⟨π,x,y,a,b,r⟩:=straighten s.away h
  have p : ∀ᶠ t in atTop,leanOn (q t ∘ π) := by
    filter_upwards [flat] with t ht
    obtain ⟨n,k,j⟩:=ht
    exact ⟨n,k,fun i j'=>j (π i) (π j')⟩
  obtain ⟨n,k,c⟩:=ordered (Oar.transfer π s) (w.perm s.run.mass π) r a b p
  refine ⟨n,k,?_⟩
  intro t ht i j
  simpa using c t ht (π.symm i) (π.symm j)

end LinePack
