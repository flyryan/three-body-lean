module

public import Sill.Clear
public import Shadow.Defect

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
def edge (_ y x : ℝ) := (Tilt.root (x^2+y^2))⁻¹^3*y/x

variable (d : Deck m u b L x y z k a)
include d

lemma fee (sp : 0<s) (f : T i=0) :
    Crown.shell (slide AX Z c) AY AX (load m T) edge r s i =
    flow m (diagonal (band m u AX Z (angleTag a k s) (r-c)) (slope AX T)) AY i := by
  unfold Crown.shell flow
  apply sum_congr rfl
  intro j _
  unfold Crown.atom load
  rw [hit_line d sp]
  unfold diagonal band cell line
  split
  · rw [edge,stone,len,(d.norms i j).1,slope,f]
    simp only [site,Ridge.diff]
    ring
  · simp

omit d [Fintype ι] in
lemma twin (e : Mirror m X Y Z τ) (c : ℝ) (i : ι) :
    Crown.Twin (slide X Z c) Y X m i (τ i) :=
  ⟨⟨by simp only [slide,e.keep,e.fix],e.turn i,e.fix i⟩,e.mass i⟩

lemma cancel (N : Ridge.Chart (slide AX Z c) AY AX)
    (e : Mirror m AX AY Z τ) (odd : ∀ i,T (τ i)= -T i)
    (fits : ∀ g∈bins m u,mixed g → ∀ r,
      axial AY (flow m (diagonal (band m u AX Z g r) (slope AX T)) AY)) :
    Crown.Test (slide AX Z c) AY AX (load m T) edge := by
  refine ⟨Shadow.supported (twin e c) odd,?_,?_,?_⟩
  · intro x y z
    simp [edge,neg_div]
  · intro x y z n l
    have p : 0<z^2+y^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero n)
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (root_pos p).ne')) n) l
  · intro i j t r s
    obtain ⟨i₀,j₀⟩ := Shadow.gone N (twin e c) d.mass odd t
    by_cases v : ∃ i j,Ridge.Hit (slide AX Z c) AY AX r s i j
    · obtain ⟨p,q,f⟩ := v
      have sp : 0<s := pos_of_mul_pos_left
        (f.rate ▸ (abs_pos.mpr (sub_ne_zero.mpr f.side))) (abs_nonneg _)
      have g := (hit_line d sp).mp f
      obtain ⟨h,w⟩ := fits _ (g.1 ▸ tagged m u p q) ((angle_mixed d.distinct).mpr sp.ne') (r-c)
      rw [fee d sp i₀,fee d sp j₀,w i,w j,t.north,mul_neg,add_neg_cancel]
    · push Not at v
      simp [Crown.shell,Crown.atom,v]

lemma discard (e : Mirror m AX AY Z τ) (q : Quiet m u y) (t : Tones m u AX AY Z)
    (w : ¬L.Holds Z) (odd : ∀ i,T (τ i)= -T i)
    (fits : ∀ g∈bins m u,mixed g → ∀ r,
      axial AY (flow m (diagonal (band m u AX Z g r) (slope AX T)) AY)) :
    ∀ i, T i=0 := by
  obtain ⟨c,N⟩ := chart d q t w
  obtain ⟨r,s,l⟩ := Ridge.choose N
  obtain ⟨i,p⟩ := e.zero
  intro j
  obtain ⟨v,h⟩ := (cancel d N e odd fits).all N l p j
  exact (Shadow.gone N (twin e c) d.mass odd h).1

end Sill
