module

public import Sill.Responses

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
lemma deviation (w : Spot m X Y L) (v : even P) (h : flow m P X=Z) (f : ¬L.Holds Z) :
    ∃ i j, P i j≠0 ∧ (Z j-Z i) ≠ (link m Z X/link m X X)*(X j-X i) := by
  let r := link m Z X/link m X X
  let U := Z-r • X
  by_contra! n
  have k : flow m P U=0 := by
    funext i
    unfold flow U
    refine sum_eq_zero ?_
    intro j _
    by_cases e : P i j=0
    · rw [e,mul_zero,zero_mul]
    have a : Z j-Z i=r*(X j-X i) := n i j e
    have e' : (Z-r • X) j-(Z-r • X) i=0 := by
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination a
    rw [e',mul_zero]
  have g : link m U X=0 := by
    rw [link_comm,show U=Z-r • X from rfl,link_sub,link_comm m X Z,
      show r*link m X X=link m Z X from div_mul_cancel₀ _ w.positiveX.ne',sub_self]
  have t : link m U Z=0 := by
    rw [←h,Loom.symmetry v,k]
    simp [link]
  have p : ∃ i,U i≠0 := by
    by_contra! e
    apply f
    apply w.hX.both w.hX (p:=r) (r:=0)
    intro i j
    simp only [U,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at e
    linear_combination e i-e j
  have l := link_pos w.mass p
  have z : link m U (Z-r • X)=0 := by rw [link_sub,t,g,mul_zero,sub_zero]
  exact l.ne' z

lemma discount (m : ι→ℝ) (u : Row ι ℝ) (h : Profile) (x : V ℝ) :
    flow m (stripe m u h) (site m u x) = rows m u h (angle u x) := by rw [flow_level m _ (angle u x),Loom.piece]

lemma energy (v : ∀ i,0<m i) (l : Apart u) (e : line m u X Z h r i j)
    (f : T i≠T j) (t : ∑ i,m i*T i=0) : link m T (flow m (band m u X Z h r) T)<0 := by
  have a := Ridge.energy line_flip v l e f
  rw [stable_mid t] at a
  rw [link_comm,line_eq]
  exact a

variable (d : Deck m u b L x y z k a)
include d

lemma untied (l : mixed h) (w : Z=rows m u h UX) (f : ¬L.Holds Z) :
    ∃ r, link m Z AX≠r*link m AX AX ∧
      link m AX (flow m (band m u AX Z h r) AX)<0 ∧
      link m AY (flow m (band m u AX Z h r) AY)<0 := by
  obtain ⟨i,j,t,u₀⟩ := deviation (around d) (stripe_even m u h) ((discount m u h x).trans w.symm) f
  have h₀ : tag m u i j=h := by
    by_contra n
    simp [stripe,n] at t
  obtain ⟨l₁,l₂⟩ := oblique d (h₀.symm ▸ l)
  have x₀ : AX i ≠ AX j := by
    rw [ne_comm,←sub_ne_zero,Ridge.diff]
    exact sub_ne_zero.mpr l₁
  have y₀ : AY i ≠ AY j := by
    rw [ne_comm,←sub_ne_zero,Ridge.diff]
    exact sub_ne_zero.mpr l₂
  let r := slope AX Z i j
  have e : line m u AX Z h r i j := ⟨h₀,rfl⟩
  refine ⟨r,?_,energy d.mass d.disjoint e x₀ (around d).zeroX,
    energy d.mass d.disjoint e y₀ (around d).zeroY⟩
  intro g
  apply u₀
  rw [g,mul_div_cancel_right₀ _ (around d).positiveX.ne']
  exact (div_eq_iff (sub_ne_zero.mpr x₀.symm)).mp rfl

end Sill
