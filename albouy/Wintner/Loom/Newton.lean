module

public import Loom.TestPlane

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {i j i' j' : Label} {P : Label→Label→ℝ}
  {L : Grid Label}

variable {u b : Row Label ℝ} {x y z : V ℝ} {k a d : ℝ} {h : Profile}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}

/-- For four asymptotically distinct velocities outside the central-configuration
locus, a moving plane forces an actual symmetry of the motion or a reflection
or half-turn of the limiting velocity configuration. All three options require
at least two equal masses. -/
theorem moving_plane {G : ℝ}
    (hG : 0<G) (hm : ∀ i, 0<m i)
    (op : IsOpen I) (conn : IsPreconnected I) (h : ∀ t ∈ I,Apart (q t))
    (dq : ∀ t∈I,HasDerivAt q (v t) t)
    (dv : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (late : ∀ᶠ t in atTop,t∈I) (distinct : Apart u)
    (limit : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (flat : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (changing : ¬Plane I q) (independent : Independent (fun i=>G*m i) u) :
    (∃ i j,i≠j ∧ m i=m j) ∧ (Oar.Symmetry m I q v ∨ Pattern m u) := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
  by_cases w : Oar.Symmetry m I q v
  · refine ⟨?_,.inl w⟩
    obtain ⟨σ,⟨i,d⟩,_,r,_⟩ := w
    exact ⟨_,_,d,r i⟩
  have t := first_case hG hm s flat changing independent w
  refine ⟨?_,.inr t⟩
  obtain ⟨σ,e,_,p,r,_⟩ := t
  obtain ⟨i,d⟩ := p.moved
  exact ⟨_,_,d,r i⟩

end Loom
