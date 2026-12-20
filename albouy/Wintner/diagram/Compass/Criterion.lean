module

public import Compass.Automorphisms
public import Compass.Distinct
public import Compass.Exact

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- The repeated velocity is at the apex. -/
def Triangle (u : Row Label ℝ) :=
  ∃ e : Fin 4 ≃ Label, u (e 1)=u (e 0) ∧
    (u (e 2)-u (e 0)) ⨯₃ (u (e 3)-u (e 0))≠0

/-- Either four different velocities forming a noncentral configuration
or three velocities forming a triangle. No ordering of the masses is required. -/
def Covered (G : ℝ) (m : Label → ℝ) (u : Row Label ℝ) :=
  (Four.Apart u ∧ Beam.Independent (fun i=>G*m i) u) ∨ Triangle u

theorem geometric (a : Four.Apart u ∨ Triangle u) :
    Pass m u ↔ Flat u ∧ Moves m u := by
  refine ⟨fun s=>⟨s.1,s.moves⟩,?_⟩
  rintro ⟨f,z⟩
  rcases a with w|⟨e,x,y⟩
  · obtain ⟨σ,⟨i,n⟩,p,q⟩:=z
    exact (unordered w).mpr ⟨f,σ,⟨i,fun h=>n (congrArg u h)⟩,p,q⟩
  have b : All (e 0) (e 1) (e 2) (e 3) := by
    constructor <;> exact e.injective.ne (by decide)
  exact (apex_iff b x y).mpr (exchange b x y z)

lemma pass_iff (g : 0<G) (p : ∀ i,0<m i) (a : Covered G m u) :
    Realizable G m u ↔ Pass m u := by
  rcases a with ⟨d,r⟩|⟨e,h,z⟩
  · exact distinct g p d r
  exact repeated g p e h z

/-- A geometric existence test. The permutation need not be supplied in
advance, and may have any order. The action on velocity points must be nontrivial. -/
theorem criterion (g : 0<G) (p : ∀ i,0<m i) (a : Covered G m u) :
    Realizable G m u ↔ Flat u ∧ Moves m u :=
  (pass_iff g p a).trans (geometric (a.imp_left And.left))

theorem sufficient (g : 0<G) (p : ∀ i,0<m i) (a : Four.Apart u ∨ Triangle u)
    (f : Flat u) (s : Moves m u) : Realizable G m u := by
  have z:=(geometric a).mpr ⟨f,s⟩
  rcases a with d|⟨e,h,t⟩
  · exact z.realize g p d
  exact (repeated g p e h t).mpr z

namespace Input
variable {x : Input}

/-- For fixed limiting velocities, only six rational squared speeds are needed
besides the masses. Their directions and the common drift do not enter the code. -/
theorem known (g : 0<G) (p : ∀ i,0<x.masses i)
    (e : edge u=x.squares) (a : Covered G x.masses u) :
    x.test=true ↔ Realizable G x.masses u := by
  rw [x.test_ok,←e,←diagram_iff,pass_iff g p a]

/-- Valid for arbitrary rational data under the stated implication.
In particular a non-Euclidean table or a tetrahedron is rejected. -/
theorem raw_iff (g : 0<G) (p : ∀ i,0<x.masses i)
    (a : ∀ u,edge u=x.squares → Covered G x.masses u) :
    x.test=true ↔ ∃ u,edge u=x.squares ∧ Realizable G x.masses u := by
  rw [x.test_ok,raw]
  exact exists_congr fun u=>and_congr_right fun e=>(pass_iff g p (a u e)).symm

end Input

end Compass
