module

public import Tide.Physical

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
variable {F H U : bk} {F' H' : cz} {n : ℕ}
local notation "der" => (PowerSeries.derivative (R:=ps))
local notation "derZ" => (PowerSeries.derivative (R:=ℂ))
variable {Q W : bk}
lemma Level.position (l : ∀ j, Level R c Q W j)
    (w : Scaled R c 0 (atₑ 0 Q) A) : Signal R c 0 Q (zc A) := by
  intro i
  rw [PowerSeries.coeff_C]
  split
  · subst i
    simpa using w
  · exact (l i).pos.bump (by omega)

def drop (Q : bk) := PowerSeries.mk (fun i => atₑ (i+1) Q)
lemma drop_coeff (Q : bk) (i : ℕ) : atₑ i (drop Q) = atₑ (i+1) Q :=
  PowerSeries.coeff_mk _ _
lemma rebuild (Q : bk) : Q=bc (atₑ 0 Q)+bx*drop Q := by
  ext i
  cases i with
  | zero => simp
  | succ i => rw [map_add,PowerSeries.coeff_succ_X_mul,drop_coeff];simp

lemma Level.offset (l : ∀ j, Level R c Q W j)
    (w : Scaled R c 0 (atₑ 1 Q) A) : Signal R c 0 (drop Q) (zc A) := by
  intro i
  rw [PowerSeries.coeff_C,drop_coeff]
  split
  · subst i
    simpa using w
  · exact (l (i+1)).pos.bump (by omega)

lemma Level.first (l : Level R c Q W 1) : Ready R c 0 (atₑ 1 Q) := by simpa using l.pos

def fluct (Q : bk) := (Q+bc (atₑ 0 Q))*drop Q

lemma square (Q : bk) : Q^2= bc ((atₑ 0 Q)^2) + bx*fluct Q := by
  rw [map_pow,fluct,mul_left_comm bx, ←sub_eq_iff_eq_add'.mpr (rebuild Q)]
  ring

lemma Signal.change (d : Route b z R) (u : Signal R c 0 Q (zc A))
    (v : Signal R c 0 (drop Q) (zc B)) :
    Signal R c 0 (fluct Q) (zc (2*A*B)) := by
  have h : Scaled R c 0 (atₑ 0 Q) A := by simpa using u 0
  have t := (u.add d (constant d h)).mul d v
  rw [show 2*A*B=(A+A)*B by ring,map_mul,map_add]
  simpa only [zero_add,fluct] using t

end Tide
