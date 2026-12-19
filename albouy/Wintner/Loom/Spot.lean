module

public import Loom.Line
public import Loom.Fourth

@[expose] public section
noncomputable section
namespace Loom
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}

open Wake
variable {P : ι→ι→ℝ} {T : ι→ℝ}

structure Spot (m X Y : ι→ℝ) (L : Grid ι) : Prop where
  mass : ∀ i,0<m i
  hX : L.Holds X
  hY : L.Holds Y
  base : area L.o L.a L.c X Y≠0
  zeroX : ∑ i,m i*X i=0
  zeroY : ∑ i,m i*Y i=0
  normal : link m X Y=0

namespace Spot
variable (p : Spot m X Y L)
include p

lemma varied : ∃ i j,Y i≠Y j := by
  by_contra! u
  apply p.base
  simp [area,u L.a L.o,u L.c L.o]

lemma positiveX : 0<link m X X := by
  apply link_pos p.mass
  by_contra! f
  exact p.base (by simp [area,f])

lemma positiveY : 0<link m Y Y := by
  apply link_pos p.mass
  by_contra! f
  exact p.base (by simp [area,f])

lemma height_only (e : L.Holds Z) (q : link m X Z=0) :
    ∃ t,∀ i j,Z i-Z j=t*(Y i-Y j) := by
  obtain ⟨r,s,v⟩ := p.hX.join p.hY e p.base
  have a := expand v m X p.zeroX L.o
  rw [p.normal,q,mul_zero,add_zero] at a
  have f := (mul_eq_zero.mp a.symm).resolve_right p.positiveX.ne'
  exact ⟨s,fun i j=>by simpa [f] using v i j⟩

lemma cross_only (e : L.Holds Z) (q : link m Y Z=0) :
    ∃ t,∀ i j,Z i-Z j=t*(X i-X j) := by
  obtain ⟨r,s,v⟩ := p.hX.join p.hY e p.base
  have a := expand v m Y p.zeroY L.o
  rw [link_comm m Y X,p.normal,q,mul_zero,zero_add] at a
  have f := (mul_eq_zero.mp a.symm).resolve_right p.positiveY.ne'
  exact ⟨r,fun i j=>by simpa [f] using v i j⟩

lemma narrow (t : even P) (o : axial Y (flow m P X)) (u : L.Holds (flow m P Z))
    (v : link m Y Z=0) : axial Y (flow m P Z) := by
  have r : link m X (flow m P Z)=0 := by
    rw [symmetry t]
    exact o.link_mul _ _ (by rw [link_comm,v])
  obtain ⟨s,v⟩ := p.height_only u r
  have f : Comb X Y (flow m P Z) 0 s := fun i j=>by simpa using v i j
  exact ⟨s,fun i=>by simpa [stable_mid (balance t m Z),stable_mid p.zeroY] using comb_mid p.mass f i⟩

end Spot

end Loom
