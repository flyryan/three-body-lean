module

public import Sill.Reserve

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
omit [Fintype ι] in
lemma slope_even (X Z : ι→ℝ) : even (slope X Z) := slope_flip X Z

lemma contract (p : ∀ i j,P i j≠0 → X j≠X i) :
    flow m (diagonal P (slope X T)) X=flow m P T := by
  funext i
  apply Finset.sum_congr rfl
  intro j _
  unfold diagonal
  by_cases h : P i j=0
  · simp [h]
  rw [slope,←mul_assoc,mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (p i j h))]

lemma transfer_link (a : even P) (p : ∀ i j,P i j≠0 → X j≠X i) :
    link m X (flow m (diagonal P (slope X T)) Y)=link m T (flow m P Y) := by
  rw [Loom.symmetry (even_diag a (slope_even _ _)),contract p,Loom.symmetry a]

lemma cross_iff (w : axial Y Z) (j : link m Y Z≠0) : link m T Z=0 ↔ link m T Y=0 := by
  obtain ⟨c,e⟩ := w
  have f (A : ι→ℝ) : link m A Z=c*link m A Y := by
    unfold link
    rw [mul_sum]
    refine sum_congr rfl (fun i _=>?_)
    rw [e]
    ring
  have n : c ≠ 0 := by
    rintro rfl
    exact j (by rw [f,zero_mul])
  rw [f,mul_eq_zero,or_iff_right n]

variable (d : Deck m u b L x y z k a)
include d

lemma mixed_side (n : mixed g) (p : ∀ i j,P i j≠0 → tag m u i j=g)
    (i j : ι) (f : P i j≠0) : AX j≠AX i ∧ AY j≠AY i := by
  obtain ⟨l,t⟩ := oblique d ((p i j f).symm ▸ n)
  rw [←sub_ne_zero,Ridge.diff,←sub_ne_zero (a:=AY j),Ridge.diff]
  exact ⟨sub_ne_zero.mpr l,sub_ne_zero.mpr t⟩

lemma off_center (w : Z=rows m u h UX) (n : mixed h) (q : Quiet m u y)
    (c : h∈bins m u) : (∑ i,m i*Z i=0) ∧ link m Z AY=0 := by
  rw [w,link_comm]
  refine ⟨?_,dot_free d q c n⟩
  rw [←Loom.piece]
  exact Loom.balance (stripe_even _ _ _) _ _

lemma outside (w : Z=rows m u h UX) (n : mixed h) (q : Quiet m u y)
    (c : h∈bins m u) (o : link m Z AX≠r*link m AX AX)
    (v : even P) (e : carries m AX AY Z u L P) :
    link m AX (flow m (diagonal (band m u AX Z h r) P) AY)=0 := by
  have t := off_center d w n q c
  apply off_axis (around d) t.1 t.2 (even_diag (band_even _ _ _ _ _ _) v) _ (e _ c n r) o
  intro i j f
  exact on_band d n (left_ne_zero_of_mul f)

end Sill
