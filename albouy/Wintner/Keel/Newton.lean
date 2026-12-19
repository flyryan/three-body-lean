module

public import Keel.Parity

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

/-- For four bodies with distinct noncentral asymptotic velocities,
coplanarity at late times forces a fixed plane or a symmetry of the entire motion. -/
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
    (∃ i j,i≠j ∧ m i=m j) ∧ Oar.Symmetry m I q v := by
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton hG hm op conn h dq dv,late,distinct,limit⟩
  suffices f : Oar.Symmetry m I q v by
    refine ⟨?_,f⟩
    obtain ⟨σ,⟨i,d⟩,_,r,_⟩ := f
    exact ⟨_,_,d,r i⟩
  by_contra a
  obtain ⟨b,L,x,y,z,k,r,τ,o,d,w⟩ := Shuttle.special hG hm s flat changing independent a
  obtain ⟨Z,p,j⟩ := Lath.residual (Loom.around d.deck) d.stray
  obtain ⟨j,l⟩ := blocks p d s flat j w
  exact a (Shuttle.dynamic hG d.deck s w d.warp (linked p d j l))

end Keel
