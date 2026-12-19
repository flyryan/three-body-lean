module

public import Bank.Surface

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

lemma from_x (m X : ι→ℝ) (j₀ : Chart q v Q W K) (x : V ℝ) :
    Read (build m X q x) (weigh m X (column Q x)) :=
  Read.sum (F:=fun i t=>m i*X i*(atScale q t i ⬝ᵥ x)) _ fun i _=>
    (Read.fixed _).mul (by_axis (F:=atScale q) j₀.pos x i)

lemma from_z (p : ∑ i,m i*X i=0) (c : NormalChart q v z r C D) :
    Read (build m X q z) (bx * weigh m X C) := by
  apply (Read.sum (U:=fun i => bc (pc (m i*X i))*C i)
    (F:=fun i t=>m i*X i*height q z r i t) univ
    (fun i _=>(Read.fixed _).mul (c.pos i))).shift.congr
  filter_upwards with t
  simp only [height,mul_sub,sum_sub_distrib,←sum_mul,p,zero_mul,sub_zero,div_eq_mul_inv,
    build,atScale,Pi.smul_apply,smul_dotProduct,smul_eq_mul]
  rw [sum_mul]
  exact sum_congr rfl fun _ _=>by ring

def Constraint (m X Y Z : ι→ℝ) (P B C : ι→bk) := slab
  (weigh m X P) (weigh m Y P) (weigh m Z P) (weigh m X B) (weigh m Y B)
  (weigh m Z B) (weigh m X C) (weigh m Y C) (weigh m Z C)=0

lemma surface (d : Deck m u b L x y z k a) (e : ∀ᶠ t in atTop,leanOn (q t))
    (p : ∑ i,m i*Z i=0) (j₀ : Chart q v Q W K) (c : NormalChart q v z r C D) :
    Constraint m AX AY Z (column Q x) (column Q y) C := by
  have sx := from_x m AX j₀ x
  have sy := from_x m AY j₀ x
  have sz := from_x m Z j₀ x
  have tx := from_x m AX j₀ y
  have ty := from_x m AY j₀ y
  have tz := from_x m Z j₀ y
  have ux := from_z (around d).zeroX c
  have uy := from_z (around d).zeroY c
  have uz := from_z p c
  have h := ((sx.mul ((ty.mul uz).sub (uy.mul tz))).sub
    (sy.mul ((tx.mul uz).sub (ux.mul tz)))).add (sz.mul ((tx.mul uy).sub (ty.mul ux)))
  apply mul_left_cancel₀ (show bx≠0 from PowerSeries.X_ne_zero)
  rw [mul_zero]
  have k := h.eq Read.nil (by
    filter_upwards [e] with t r
    obtain ⟨n,hn,w⟩ := r
    exact kernel (ray_nonzero d hn) (flatten d (around d).zeroX t w)
      (flatten d (around d).zeroY t w) (flatten d p t w))
  unfold slab
  linear_combination k

end Bank
