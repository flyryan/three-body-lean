module

public import Sill.Ground

@[expose] public section
noncomputable section
namespace Sill
open Set Filter Topology Polynomial

open Four hiding gap
open Tilt hiding pairs
open Horizon hiding cut Ready grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r : ℝ} {i j : ι}
open Sail
variable {g : Profile} {n : V ℝ}
open Shadow
open Tide hiding link
open Reef Foam

local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))
local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {c : ℝ} {R : Graph}
variable {α : ℂ} {h : Profile} {F H : bk}
variable {J : Row ι ℂ} {A B : ℂ} {N : ℕ}
variable {c₁ c₂ c₃ : ℤ}
local notation "ve" => (V bk)
local notation "vz" => (V cz)
variable {L : Grid ι} {k a : ℝ}
open Wake
open Inlet Shoal Loom
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {f w t : ps} {p : ℤ}
variable {Z T U : ι→ℝ} {i' j' : ι} {P : ι→ι→ℝ}
variable {t' : ℝ}
local notation "AX" => site m u x
local notation "AY" => site m u y
local notation "UX" => angle u x
local notation "UY" => angle u y
variable {s : ℝ}
variable {τ : Equiv.Perm ι}
local notation "DX" => skew τ 1 (angle b x)
local notation "DY" => skew τ (-1) (angle b y)
theorem reference {G : ℝ} (N : 4<Fintype.card ι) (hG : 0<G)
    (s : Separate (fun i=>G*m i) I q v u) (o : Gives (fun i=>G*m i) q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (l : Left (fun i=>G*m i) u b L x y z k a) :
    ∃ T q' v', Separate (fun i=>G*m i) (Ioi T) q' v' u ∧ Chords.History m (Ioi T) q' v' := by
  obtain ⟨T,q',v',r⟩ := l.deck.companion s o e l.horiz
  refine ⟨T,q',v',r.second,?_⟩
  apply (Chords.local_iff r.second.run hG (by omega) (tilted l.deck r.second r.alt)).mp
  exact confined r.second (Oar.cell r.second r.alt l.deck.fit
    (fun _ => l.deck.closed l.horiz (fit_y l.deck l.quiet)) (L.closed _))

theorem possibilities {G : ℝ} (N : 4<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (d : Independent (fun i=>G*m i) u)
    (f : ¬Oar.Symmetry m I q v) : Fintype.card ι=5 ∨ Fintype.card ι=7 := by
  obtain ⟨_,_,_,_,_,_,_,l,o⟩ := failure N hG hm s e np d f
  obtain ⟨_,_,_,_,w⟩ := reference N hG s o e l
  have g := w.count
  omega

/-- Six or at least eight bodies, under a separated noncentral escape. -/
theorem moving_plane [DecidableEq ι] {G : ℝ}
    (N : Fintype.card ι=6 ∨ 8≤Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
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
  have f : Oar.Symmetry m I q v := by
    by_contra c
    have w := possibilities (by omega) hG hm s flat changing independent c
    omega
  refine ⟨?_,f⟩
  obtain ⟨σ,⟨i,d⟩,_,r,_⟩ := f
  exact ⟨_,_,d,r i⟩

end Sill
