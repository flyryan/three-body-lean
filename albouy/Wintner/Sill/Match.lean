module

public import Sill.Axes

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
def kernel (_ y x : ℝ) := (Tilt.root (x^2+y^2))⁻¹^3*y

open Crown
variable (d : Deck m u b L x y z k a)
include d

lemma shell_eq (sp : 0<s) :
    shell (slide AX Z c) AY AX m kernel r s i =
      flow m (band m u AX Z (angleTag a k s) (r-c)) AY i := by
  unfold shell flow
  apply sum_congr rfl
  intro j _
  unfold Crown.atom
  rw [hit_line d sp]
  unfold band cell line
  split
  · rw [kernel,stone,len,(d.norms i j).1, Ridge.diff,Ridge.diff]
    ring
  · simp

lemma echo (e : Tones m u AX AY Z) (c : ℝ) :
    Crown.Test (slide AX Z c) AY AX m kernel := by
  refine ⟨fun i g=>False.elim ((d.mass i).ne' g),?_,?_,?_⟩
  · intros
    simp [kernel]
  · intro x y z h _
    have p : 0<z^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (root_pos p).ne')) h
  · intro i j t r s
    by_cases v : ∃ i j,Ridge.Hit (slide AX Z c) AY AX r s i j
    · obtain ⟨p,q,f⟩ := v
      have sp : 0<s := pos_of_mul_pos_left
        (f.rate ▸ (abs_pos.mpr (sub_ne_zero.mpr f.side))) (abs_nonneg _)
      have g := (hit_line d sp).mp f
      obtain ⟨h,w⟩ := e _ (g.1 ▸ tagged m u p q) ((angle_mixed d.distinct).mpr sp.ne') (r-c)
      rw [shell_eq d sp,shell_eq d sp,w i,w j,t.north,mul_neg,add_neg_cancel]
    · push Not at v
      simp [shell,Crown.atom,v]

structure Mirror (m X Y Z : ι→ℝ) (τ : Equiv.Perm ι) : Prop where
  rev : ∀ i, τ (τ i)=i
  mass : ∀ i, m (τ i)=m i
  move : ∃ i, τ i≠i
  zero : ∃ i,Y i=0
  fix : ∀ i, X (τ i)=X i
  turn : ∀ i, Y (τ i)= -Y i
  keep : ∀ i, Z (τ i)=Z i

theorem reflect (N : 4 < Fintype.card ι) (q : Quiet m u y) (t : Tones m u AX AY Z)
    (w : ¬L.Holds Z) : ∃ τ,Mirror m AX AY Z τ := by
  obtain ⟨c,h⟩ := chart d q t w
  obtain ⟨r,s,f⟩ := Ridge.choose h
  obtain ⟨i,g⟩ : ∃ i, AY i=0 := by
    by_contra! p
    exact N.not_ge (h.four p)
  have e := (echo d t c).all h f g
  let τ := (twice h m).toPerm
  have t' (i : ι) : Twin (slide AX Z c) AY AX m i (τ i) := chosen (e i)
  refine ⟨τ,twice h m,fun i=>(t' i).eq,?_,⟨i,g⟩,fun i=>(t' i).same,fun i=>(t' i).north,?_⟩
  · by_contra! no
    have p (i : ι) : AY i=0 := by
      have v := (t' i).north
      rw [no i] at v
      linarith
    obtain ⟨a,b,n,_⟩ := h.uneven
    exact n ((p a).trans (p b).symm)
  · intro j
    have a := (t' j).east
    unfold slide at a
    rw [(t' j).same] at a
    exact add_right_cancel a

end Sill
