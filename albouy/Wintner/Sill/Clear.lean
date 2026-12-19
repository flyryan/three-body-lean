module

public import Sill.Oppose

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
lemma multiplier (l : ∀ i j, Z i-Z j=c*(X i-X j)) (m T : ι→ℝ) (P : ι→ι→ℝ) :
    link m T (flow m P Z)=c*link m T (flow m P X) := by
  have e : Comb X X Z c 0 := fun i j=>by rw [l,zero_mul,add_zero]
  unfold link
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [portion e]
  ring

lemma same_axis (t : Spot m X Y L) (e : Mirror m X Y Z τ) (l : L.Holds U) :
    ∃ c, ∀ i j, skew τ (-1) U i-skew τ (-1) U j=c*(X i-X j) := by
  obtain ⟨f,g,w⟩ := t.hX.join t.hY l t.base
  refine ⟨2*f,fun i j=>?_⟩
  have q := w (τ i) (τ j)
  rw [e.fix,e.fix,e.turn,e.turn] at q
  unfold skew
  linear_combination w i j+q

variable (d : Deck m u b L x y z k a)
include d

lemma clean_x (o : link m Z AX≠r*link m AX AX)
    (w : Z=rows m u h UX) (n : mixed h) (q : Quiet m u y) (c : h∈bins m u)
    (k : Tones m u AX AY Z) (v : link m AY (flow m (band m u AX Z h r) AY)<0)
    (p : carries m AX AY Z u L (slope AX T)) : link m T AY=0 := by
  have a := outside d w n q c o (slope_even _ _) p
  have b := mixed_side d (P:=band m u AX Z h r) n (fun _ _ z=>(within z).1)
  rw [transfer_link (band_even _ _ _ _ _ _) (fun i j e=>(b i j e).1)] at a
  exact (cross_iff (k _ c n r) v.ne).mp a

lemma clean_y (o : link m Z AX≠r*link m AX AX)
    (w : Z=rows m u h UX) (n : mixed h) (q : Quiet m u y) (c : h∈bins m u)
    (v : link m AX (flow m (band m u AX Z h r) AX)<0)
    (p : carries m AX AY Z u L (slope AY T))
    (e : ∃ c, ∀ i j,T i-T j=c*(AX i-AX j)) : ∀ i j,T i-T j=0 := by
  obtain ⟨a,j⟩ := e
  have f := outside d w n q c o (slope_even _ _) p
  have b := mixed_side d (P:=band m u AX Z h r) n (fun _ _ z=>(within z).1)
  rw [contract (fun i j e=>(b i j e).2),multiplier j] at f
  have m := (mul_eq_zero.mp f).resolve_right v.ne
  intro i j'
  rw [j,m,zero_mul]

lemma clean (s : Separate m I q v u) (o : Gives m q u b)
    (t : ∀ᶠ t in atTop,leanOn (q t)) (q' : Quiet m u y) (j : mixed h) (n : h∈bins m u)
    (w : Z=rows m u h UX) (e : Mirror m AX AY Z τ) (u₀ : ¬L.Holds Z) :
    link m DX AY=0 ∧ ∀ i j,DY i-DY j=0 := by
  obtain ⟨r,off,x₀,y₀⟩ := untied d j w u₀
  obtain ⟨x',y'⟩ := motions d e s o t q' j n w
  have k : Tones m u AX AY Z := w.symm ▸ force_bands d s o t q' j n
  exact ⟨clean_x d off w j q' n k y₀ x',clean_y d off w j q' n x₀ y'
    (same_axis (around d) e (held d s o t))⟩

lemma response (w : Z=rows m u h UX) (n : mixed h) (q : Quiet m u y) (c : h∈bins m u)
    (l : mixed g) (p : g∈bins m u)
    (f : link m T AY=0) (t : carries m AX AY Z u L (slope AX T)) (r : ℝ) :
    axial AY (flow m (diagonal (band m u AX Z g r) (slope AX T)) AY) := by
  have b := off_center d w n q c
  apply close_band d l b.1 b.2 (slope_even _ _) (t _ p l) _ r
  have x' : ∀ i j,stripe m u g i j≠0 → tag m u i j=g := by
    intro i j t
    by_contra e
    exact t (by simp [stripe,e])
  rw [transfer_link (stripe_even _ _ _) (fun i j z=>(mixed_side d l x' i j z).1),
    discount]
  exact (mixed_axial d q p l).link_mul _ _ f

end Sill
