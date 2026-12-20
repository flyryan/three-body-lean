module

public import LinePack.No14
public import LinePack.No52
public import LinePack.No10
public import LinePack.No38
public import LinePack.No56

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {x y l G : ℝ}

theorem ruled_out (K : Type) [Field K] [CharP K 67] : ¬LineSeries.Five K := by
  rintro (h|h|h|h|h)
  · exact no14 K h
  · exact no52 K h
  · exact no10 K h
  · exact no38 K h
  · exact no56 K h

theorem barrier {a b δ t p g : ℝ} (w : m 0=195)
    (bal : Balanced m x y l) (c : Family m x y l a b δ t p g)
    (h : 2<x) (k : x<y) (d : Chart x y l (m 1) (m 2) (m 3)) : False := by
  obtain ⟨A,r,e⟩:=d
  exact ruled_out (FieldAt A) (LineSeries.five c bal (e.spec w h k))

/-- This formulation also applies to any other diagram admitting the same
specialization and having no equal masses. -/
theorem fixed_of_chart (s : Separate m I q v u) (r : InOrder u x y)
    (h : 2<x) (k : x<y) (flat : ∀ᶠ t in atTop,leanOn (q t))
    (hm : Function.Injective m)
    (chart : ∀ l:ℝ, Balanced (mass m) x y l →
      Chart x y l (mass m 1) (mass m 2) (mass m 3)) : Plane I q := by
  by_contra np
  by_cases d : Beam.Independent m u
  · have b:=Beam.classification (m:=m) (by decide) zero_lt_one
      (by simpa only [one_mul] using s) flat np (r.straight s.away)
      (by simpa only [one_mul] using d)
    obtain ⟨π,f,_,p,_⟩:=b.symmetry s.run.mass
    exact f (Equiv.ext (fun i=>hm (p i)))
  obtain ⟨ν,b,hc⟩:=r.central h k s d
  obtain ⟨σ,a,β,δ,t,p,g,y₀,c⟩:=oriented hc r flat np
  exact barrier (mass_zero (s.run.mass 0)) y₀ c h k (chart _ y₀)

end LinePack
