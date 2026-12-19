module

public import Sill.Answer
public import Pier.Pole
public import Pier.Balance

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

lemma twice (m X Y : ι→ℝ) (e : even P) :
    2*link m X (flow m P Y)=
    ∑ i,∑ j,m i*m j*P i j*(X i-X j)*(Y j-Y i) := by
  let t (i j : ι) := m i*X i*(m j*P i j*(Y j-Y i))
  have h : link m X (flow m P Y)=∑ i,∑ j, t i j := by
    simp only [t,link,flow,mul_sum]
  rw [two_mul,h]
  conv_lhs => arg 1; rw [sum_comm (f:=t)]
  simp only [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold t
  rw [e j i]
  ring

lemma along_other (p : Spot m X Y L) (v : even P) (e : L.Holds (flow m P X))
    (w : link m Y (flow m P X)=0) : axial X (flow m P X) := by
  obtain ⟨s,d⟩ := p.cross_only e w
  have b : Comb X Y (flow m P X) s 0 := fun i j=>by simpa using d i j
  exact ⟨s,fun i=>by simpa only [stable_mid (Loom.balance v m X),stable_mid p.zeroX,
    zero_mul,add_zero] using comb_mid p.mass b i⟩

variable (d : Left m u b L x y z k a)
include d

lemma uncoupled (w : g∈bins m u) :
    link m AY (flow m (stripe m u g) AX)=0 := by
  by_cases h : mixed g
  · rw [discount]
    exact dot_free d.deck d.quiet w h
  apply (mul_eq_zero.mp (show 2*link m AY (flow m (stripe m u g) AX)=0 from ?_)).resolve_left
    (by norm_num)
  rw [twice _ _ _ (stripe_even m u g)]
  refine sum_eq_zero fun i _=>sum_eq_zero fun j _=>?_
  by_cases e : tag m u i j=g
  · have f : ¬mixed (tag m u i j) := e.symm ▸ h
    rw [oblique_iff d.deck] at f
    by_cases r : UX j=UX i
    · simp only [site,Ridge.diff,r,sub_self,mul_zero]
    have v : UY j=UY i := Classical.byContradiction fun a=>f ⟨r,a⟩
    simp only [site,Ridge.diff,v,sub_self,mul_zero,zero_mul]
  simp [stripe,e]

lemma parallel_x (w : g∈bins m u) : axial AX (flow m (stripe m u g) AX) := by
  apply along_other (around d.deck) (stripe_even _ _ _) _ (uncoupled d w)
  rw [discount]
  exact d.deck.entire d.horiz (fit_y d.deck d.quiet) d.deck.hX g w

lemma parallel_y (w : g∈bins m u) : axial AY (flow m (stripe m u g) AY) := by
  apply along_axis (around d.deck) (stripe_even _ _ _)
  · rw [discount]
    exact d.deck.entire d.horiz (fit_y d.deck d.quiet) d.deck.hY g w
  rw [Loom.symmetry (stripe_even _ _ _)]
  exact uncoupled d w

end Bank
