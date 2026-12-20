module

public import Compass.Graph
public import VelocityTriangle.Future
public import Horizon.Project

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
open VelocityTriangle

/-- One ordinary Newtonian tail with the two prescribed limits, coplanar at
every time and with no single normal for the whole tail. -/
def Realizable (G : ℝ) (m : Label → ℝ) (u : Row Label ℝ) :=
  ∃ T q v, Future (fun i=>G*m i) T q v u

/-- Both asymptotic rows force a time-independent symmetry. -/
theorem make (p : ∀ i,0<m i) (hu : Four.Apart u)
    (g : Design σ u) (a : ∀ i, m (σ i)=m i) :
    ∃ T q v d e, Future m T q v u ∧ ∀ t∈Ioi T,Linked σ d e (q t) ∧ Linked σ d e (v t) := by
  obtain ⟨d,e,b,s,r,f,w⟩:=g
  obtain ⟨T,q,v,h,l⟩:=Outbound.prescribe p hu b
  let U:=max T 1
  have sub : Ioi U ⊆ Ioi T := Ioi_subset_Ioi (le_max_left _ _)
  have k : Separate m (Ioi U) q v u :=
    ⟨⟨p,isOpen_Ioi,isPreconnected_Ioi,fun t z=>h.run.apart t (sub z),
      fun t z=>h.run.first t (sub z),fun t z=>h.run.second t (sub z)⟩,
      eventually_gt_atTop U,hu,h.limit⟩
  have y:=k.symmetric l 0 a s r
  refine ⟨U,q,v,d,e,⟨lt_of_lt_of_le zero_lt_one (le_max_right _ _), k.run,
    fun t z=>f _ (y t z).1,?_,k.limit,k.speeds⟩,y⟩
  intro plane
  obtain ⟨n,hn,o,j⟩:=Outbound.necessary k l plane
  exact hn (w n o j)

/-- The central case is included in this direction. -/
theorem Pass.produce (s : Pass m u) (g : 0<G) (p : ∀ i,0<m i) (hu : Four.Apart u) :
    ∃ T q v, Future (fun i=>G*m i) T q v u ∧
      ∃ σ : Equiv.Perm Label, (∃ i,σ i≠i) ∧ Function.Involutive σ ∧
        (∀ i,m (σ i)=m i) ∧ ∃ d e, ∀ t∈Ioi T,Linked σ d e (q t) ∧ Linked σ d e (v t) := by
  obtain ⟨σ,a,b,c,h⟩:=plan s hu
  obtain ⟨T,q,v,d,e,y,w⟩:=make (fun i=>mul_pos g (p i)) hu h (fun i=>by rw [c])
  exact ⟨T,q,v,y,σ,a,b,c,d,e,w⟩

theorem Pass.realize (s : Pass m u) (g : 0<G) (p : ∀ i,0<m i) (hu : Four.Apart u) :
    Realizable G m u := by
  obtain ⟨T,q,v,h,_⟩:=s.produce g p hu
  exact ⟨T,q,v,h⟩

end Compass
