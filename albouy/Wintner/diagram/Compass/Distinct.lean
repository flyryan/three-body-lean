module

public import Compass.Limits
public import VelocityTriangle.Aim
public import Keel.Newton

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- Necessary with pairwise distinct noncentral limiting velocities. Only the
position limits and eventual coplanarity are needed on the ordinary interval. -/
theorem required (g : 0<G) (p : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u)
    (f : ∀ᶠ t in atTop, Flat (q t)) (w : ¬Plane I q)
    (n : Beam.Independent (fun i=>G*m i) u) : Pass m u := by
  obtain ⟨_,σ,r,b,a,_,h⟩:=Keel.moving_plane g p s.run.open_time s.run.interval
    s.run.apart s.run.first (fun t ht i=>by
      rw [←Four.acceleration_formula]
      exact hasDerivAt_pi.mp (s.run.second t ht) i) s.late s.away s.limit f w n
  exact diagram s.away s f r b a (fun t ht i j=>(h t ht i j).2)

/-- The inverse question for four different prescribed noncentral velocities.
The sufficient implication holds even without noncentrality (Pass.realize). -/
theorem distinct (g : 0<G) (p : ∀ i,0<m i) (d : Four.Apart u)
    (n : Beam.Independent (fun i=>G*m i) u) :
    Realizable G m u ↔ Pass m u := by
  refine ⟨?_,fun h=>h.realize g p d⟩
  rintro ⟨T,q,v,H⟩
  have s : Separate (fun i=>G*m i) (Ioi T) q v u :=
    ⟨H.physical,eventually_gt_atTop _,d,H.linear⟩
  exact required g p s (s.late.mono H.planar) H.changes n

end Compass
