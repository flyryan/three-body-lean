module

public import Loom.Slope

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

def Quiet (m : ι→ℝ) (u : Row ι ℝ) (y : V ℝ) :=
  ∀ h∈bins m u,mixed h → Linear (angle u y) (rows m u h (angle u y))

variable (p : Wake.Deck m u b L x y z k a)
include p

lemma which (f : angle u y j≠angle u y i) :
    tag m u i j=angleTag a k (|angle u x j-angle u x i|/|angle u y j-angle u y i|) := by
  rw [p.classify]
  exact tag_from (sub_ne_zero.mpr f) rfl

lemma moves {d : ℝ} (hd : 0≤d) (e : i≠j) (f : tag m u i j=angleTag a k d) :
    angle u y j≠angle u y i ∧ |angle u x j-angle u x i|/|angle u y j-angle u y i|=d := by
  have h := dot_pos (sub_ne_zero.mpr (p.disjoint j i e.symm))
  rw [(p.norms i j).1] at h
  rw [p.classify] at f
  obtain ⟨t,v⟩ := tag_force p.distinct h hd f
  exact ⟨sub_ne_zero.mp t,v⟩

lemma straight (i : ι) :
    actOn m u (straightBin m u) (angle u y) i =
      rows m u (angleTag a k 0) (angle u y) i := by
  unfold rows actOn sliceSum
  apply Finset.sum_congr rfl
  intro j _
  by_cases t : angle u y j=angle u y i
  · simp [interaction,t]
  simp only [straightBin,oneBin,which p t,angle_mixed p.distinct,ne_eq,not_not]
  by_cases d : |angle u x j-angle u x i|/|angle u y j-angle u y i|=0
  · simp [d]
  have l : tag m u i j≠angleTag a k 0 := by
    intro f
    exact d (moves p le_rfl (by rintro rfl;exact t rfl) f).2
  rw [which p t] at l
  simp only [d,l,ite_false]

end Loom
