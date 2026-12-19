module

public import Bank.Force

@[expose] public section
noncomputable section
namespace Bank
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
open Sill
variable {ρ β γ η : ℝ}

structure Drift (m X Y Z : ι→ℝ) : Prop where
  center : ∑ i,m i*Z i=0
  xzero : link m X Z=0
  yzero : link m Y Z=0

lemma Drift.orthogonal (d : Drift m X Y Z) (p : Spot m X Y L) (e : L.Holds U) :
    link m Z U=0 := by
  obtain ⟨r,s,j⟩ := p.hX.join p.hY e p.base
  rw [expand j _ _ d.center L.o,link_comm _ _ X,link_comm _ _ Y,d.xzero,d.yzero]
  ring

lemma Drift.scalar (d : Drift m X Y Z) (p : Spot m X Y L) (e : L.Holds Z) :
    ∀ i,Z i=0 := by
  by_contra! c
  exact (link_pos p.mass c).ne' (d.orthogonal p e)

structure Offset (m X Y Z A B : ι→ℝ) (ρ β γ η : ℝ) : Prop where
  drift : Drift m X Y Z
  P : Comb X Y (A-Z) ρ β
  B' : Comb X Y B γ η

lemma centered_sub (a : ∑ i,m i*X i=0) (b : ∑ i,m i*Y i=0) (s : ℝ) :
    ∑ i,m i*(X-s • Y) i=0 := by
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,
    mul_left_comm _ s,←mul_sum,a,b,mul_zero,sub_zero]

lemma offset (p : Spot m X Y L) (h : L.Holds T) (U : ι→ℝ) :
    ∃ Z ρ β γ η,Offset m X Y Z U T ρ β γ η := by
  obtain ⟨γ,η,d⟩ := p.hX.join p.hY h p.base
  let B := Ridge.level m U
  let ρ := link m X B/link m X X
  let β := link m Y B/link m Y Y
  let Z := B-ρ • X-β • Y
  refine ⟨Z,ρ,β,γ,η,⟨?_,?_,?_⟩,?_,d⟩
  · exact centered_sub (centered_sub (Ridge.at_mean p.mass _ L.o) p.zeroX ρ) p.zeroY β
  · simp only [Z,link_sub,p.normal,mul_zero,ρ,div_mul_cancel₀ _ p.positiveX.ne',
      sub_self]
  · simp only [Z,link_sub,link_comm _ Y X,p.normal,mul_zero,sub_zero,β,
      div_mul_cancel₀ _ p.positiveY.ne',sub_self]
  intro i j
  simp only [Pi.sub_apply,Z,B,Pi.smul_apply,smul_eq_mul,Ridge.level]
  ring

variable (d : Left m u b L x y z k a)
include d

lemma outside (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) : ¬L.Holds Z := by
  intro w
  have e := around d.deck
  have t := e.hX.both e.hY o.P
  exact d.outside (t.both w (p:=1) (r:=1) (by intro i j; simp only [Pi.sub_apply]; ring))

lemma reserve (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η) : 0<link m Z Z := by
  apply link_pos d.deck.mass
  by_contra! f
  apply outside d o
  intro i
  simp [Grid.err,f]

end Bank
