module

public import Bank.Free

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

lemma common_quotient (e : Rate m u (site m u x) ν₁)
    (w : Paired UX (tint (J-Inlet.embed b) x) m u)
    (r : UX j≠UX i) (r' : UX j'≠UX i') :
    quotient UX (tint J x) i j - ↑(slope UX (angle b x) i j)=
    quotient UX (tint J x) i' j' - ↑(slope UX (angle b x) i' j') := by
  let p := (UX j-UX i)/(UX j'-UX i')
  have t : p*(UX j'-UX i')=UX j-UX i := div_mul_cancel₀ _ (sub_ne_zero.mpr r')
  have l (g : Profile) (h : g∈bins m u) : rows m u g UX j - rows m u g UX i =
      p*(rows m u g UX j'-rows m u g UX i') := by
    rw [←discount,e g h,e g h,e g h,e g h,←mul_sub,←mul_sub,site,
      Ridge.diff,Ridge.diff,mul_left_comm p,t]
  rw [←quotient_cut,←quotient_cut,Sill.quotient,Sill.quotient,w _ _ _ _ p l,←t,Complex.ofReal_mul,
    show algebraMap ℝ ℂ p=(p:ℂ) from rfl,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (sub_ne_zero.mpr r) (sub_ne_zero.mpr r')))]

lemma group_x (o : Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η) (r : UX j≠UX i) :
    slope UX (angle b x) i j=ρ+slope AX Z i j := by
  have h := o.P j i
  simp only [Pi.sub_apply,zero_mul,add_zero,site,Ridge.diff] at h
  rw [Sill.slope,Sill.slope,site,Ridge.diff,div_eq_iff (sub_ne_zero.mpr r),add_mul,
    div_mul_cancel₀ _ (sub_ne_zero.mpr r)]
  linear_combination h

lemma group_y (o : Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η) (r : UY j≠UY i) :
    slope UY (angle b y) i j=η := by
  rw [Sill.slope,o.B' j i,zero_mul,zero_add,site,Ridge.diff,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr r)]

lemma labels (d : Deck m u b L x y z k a)
    (o : Offset m AX AY Z (angle b x) (angle b y) ρ 0 0 η)
    (w₁ : Rate m u AX ν₁) (w₂ : Rate m u AY ν₂)
    (p : Centre g α) (l : mixed g) (t : Layered m u x y b g h α J)
    (r : tag m u i j=g) (r' : tag m u i' j'=g)
    (w : Inlet.mark m u α J i j=Inlet.mark m u α J i' j') :
    slope AX Z i j=slope AX Z i' j' := by
  have e := oblique d (i:=i) (j:=j) (r.symm ▸ l)
  have e' := oblique d (i:=i') (j:=j') (r'.symm ▸ l)
  have b₁ := common_quotient w₂ t.2.1 e.2 e'.2
  rw [group_y o e.2,group_y o e'.2] at b₁
  have l₁ := mark_identifies d p l r r' w (sub_left_inj.mp b₁)
  have f := common_quotient w₁ t.1 e.1 e'.1
  rw [l₁,group_x o e.1,group_x o e'.1,sub_right_inj,Complex.ofReal_inj,add_right_inj] at f
  exact f

end Bank
