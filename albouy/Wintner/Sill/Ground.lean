module

public import Sill.Failure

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
lemma plane_normal (s : Separate m I q v u) (l : Gives m q u b)
    (p : ∀ t∈I,∀ i j,(q t i-q t j) ⬝ᵥ n=0) :
    (∀ i j,(u i-u j) ⬝ᵥ n=0) ∧ ∀ i j, (b i-b j) ⬝ᵥ n=0 := by
  have k (i j : ι) : (u i-u j) ⬝ᵥ n=0 := by
    have h := limit_dot ((tendsto_pi_nhds.mp s.limit i).sub (tendsto_pi_nhds.mp s.limit j)) n
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [s.late] with t e
    change (0:ℝ)=(t⁻¹ • q t i-t⁻¹ • q t j) ⬝ᵥ n
    rw [←smul_sub,smul_dotProduct,p t e,smul_zero]
  refine ⟨k,fun i j=>?_⟩
  rw [sub_dotProduct]
  exact tendsto_nhds_unique (Sail.limiting l k i j)
    (tendsto_const_nhds.congr' (s.late.mono fun t ht=>(p t ht i j).symm))

variable (d : Deck m u b L x y z k a)
include d

lemma axis_orthogonal (v : ∀ i j, (u i-u j) ⬝ᵥ n=0) :
    ∀ w : V ℝ, w ⬝ᵥ z=0 → w ⬝ᵥ n=0 := by
  have e (i : ι) : (UY i-UY L.o)*(y ⬝ᵥ n)+(UX i-UX L.o)*(x ⬝ᵥ n)=0 := by
    have h := v i L.o
    rw [d.axes _ (d.flat _ _),add_dotProduct,smul_dotProduct,smul_dotProduct,sub_dotProduct,sub_dotProduct] at h
    exact h
  have ax : x ⬝ᵥ n=0 := by
    apply (mul_eq_zero.mp (show area L.o L.a L.c UX UY*(x ⬝ᵥ n)=0 from ?_)).resolve_left d.base
    unfold area
    linear_combination (UY L.c-UY L.o)*e L.a - (UY L.a-UY L.o)*e L.c
  have ay : y ⬝ᵥ n=0 := by
    apply (mul_eq_zero.mp (show area L.o L.a L.c UX UY*(y ⬝ᵥ n)=0 from ?_)).resolve_left d.base
    unfold area
    linear_combination (UX L.a-UX L.o)*e L.c - (UX L.c-UX L.o)*e L.a
  intro w h
  rw [d.axes _ h,add_dotProduct,smul_dotProduct,smul_dotProduct,ax,ay,smul_zero,smul_zero,add_zero]

lemma plane_transfer (v : ∀ i j,(u i-u j) ⬝ᵥ n=0) (nl : n≠0)
    (w : V ℝ) (h : w ⬝ᵥ n=0) : w ⬝ᵥ z=0 := by
  have e : ((n ⬝ᵥ z) • w-(w ⬝ᵥ z) • n) ⬝ᵥ z=0 := by
    rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  have r := axis_orthogonal d v _ e
  rw [sub_dotProduct,smul_dotProduct,smul_dotProduct,h,smul_zero,zero_sub,neg_eq_zero,smul_eq_mul] at r
  exact (mul_eq_zero.mp r).resolve_right (dot_pos nl).ne'

lemma tilted {I' : Set ℝ} {q' v' : ℝ→Row ι ℝ}
    (s : Separate m I' q' v' u) (r : Gives m q' u (L.project b)) :
    ¬Plane I' q' := by
  rintro ⟨n,t,p⟩
  obtain ⟨f,w⟩ := plane_normal s r p
  obtain ⟨i,j,h⟩ := (around d).varied
  have e := plane_transfer d f t _ (w i j)
  rw [sub_dotProduct,d.diffNormal,d.diffNormal] at e
  apply h
  rw [←sub_eq_zero,Ridge.diff,←d.tilt]
  exact e

end Sill
