module

public import Bank.Pressure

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
variable {X Y : ι → ℝ} {r : ℝ} {i : ι}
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
variable {Q W : Row ι bk} {K : ι→ι→bk} {C D : ι→bk} {R : Graph}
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
variable {τ : Equiv.Perm ι}
open Sill
variable {ρ β γ η : ℝ}
variable {E F₀ F₁ F₂ G₀ H₀ : ι→ps} {M : ι→ι→ps}
variable {n₀ n₁ : ℕ}
local notation "op" => Pier.D
local notation "R₀" => Pier.ray
variable {A₁ A₂ B₁ B₂ C₁ : ι→bk}
variable {P₀ B₀ : ι→bk} {j : ι}
variable {f₁ f₂ f₃ : ps} {ν₁ ν₂ : Profile→ℝ}
variable {r₀ : Profile→ps}
variable {r₁ r₂ : ℝ}
local notation "TY" => (Z+β • AY)

def sizeXg (m X Z : ι→ℝ) (a k : ℝ) (ν : Profile→ℝ) (g : Profile) :=
  6 * link m Z Z*link m X X*portionY a k g*(-ν g)

lemma negative_rate (d : Deck m u b L x y z k a)
    (w : Rate m u AX ν₁) (e : tag m u i j=g) (p : mixed g) : ν₁ g<0 := by
  subst g
  have h := ((oblique_iff d).mp p).1
  have k : AX i≠AX j := by rw [←sub_ne_zero,site,Ridge.diff];exact sub_ne_zero.mpr h.symm
  have a := Ridge.energy (Ridge.sym m u (tag m u i j)) d.mass d.disjoint
    (i:=i) (j:=j) rfl k
  rw [stable_mid (around d).zeroX] at a
  have l : link m AX (flow m (stripe m u (tag m u i j)) AX)<0 := by
    rw [link_comm,Loom.piece]
    exact a
  have f : link m AX (flow m (stripe m u (tag m u i j)) AX)=ν₁ (tag m u i j)*link m AX AX := by
    simp only [link,w _ (tagged m u i j),mul_sum]
    exact sum_congr rfl fun _ _=>by ring
  rw [f] at l
  exact neg_of_mul_neg_left l (around d).positiveX.le

lemma clear (d : Deck m u b L x y z k a)
    (e : tag m u i j=g) (p : mixed g) :
    0<left a k g ∧ 0<portionY a k g := by
  subst g
  obtain ⟨r,t⟩ := oblique d p
  exact ⟨pos_of_mul_pos_left ((sizeX d i j) ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr r))
      (sq_nonneg (len (u j-u i))),
    pos_of_mul_pos_left ((sizeY d i j) ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr t))
      (sq_nonneg (len (u j-u i)))⟩

lemma visible (d : Left m u b L x y z k a) (o : Offset m AX AY Z (angle b x) (angle b y) ρ β γ η)
    (w : Rate m u AX ν₁) :
    ∃ g∈bins m u,mixed g ∧ 0<sizeXg m AX Z a k ν₁ g ∧ 0<left a k g := by
  obtain ⟨j,i,r,t⟩ := uneven d.deck.base
  have e : mixed (tag m u i j) := (oblique_iff d.deck).mpr ⟨t,r⟩
  have c := clear d.deck rfl e
  refine ⟨_,tagged m u i j,e,?_,c.1⟩
  have b := neg_pos.mpr (negative_rate d.deck w rfl e)
  unfold sizeXg
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (reserve d o))
    (around d.deck).positiveX) c.2) b

lemma detected (p : Spot m X Y L)
    (q : drive m (kernelR K 1) (liftR Y)=
      (∑ g∈bins m u,first_x a k β 0 ν₁ g) • liftR X+f₁ • liftR Y) (Z : ι→ℝ) :
    pc (2*link m Z Z)*chooseX m X Y K=pc β*∑ g∈bins m u,Pier.first a (sizeXg m X Z a k ν₁ g) g := by
  rw [chooseX,q,testR_add,testR_mul,testR_mul,testR_lift,testR_lift,p.normal,map_zero,mul_zero,
    add_zero,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro g _
  simp only [sizeXg,Pier.first,first_x,edgePart,map_mul,map_ofNat,map_neg,map_zero]
  ring

end Bank
