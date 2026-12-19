module

public import Foam.Pole
public import Oar.Motion

@[expose] public section
noncomputable section
namespace Wake
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}


/-- Two different diagonal rates, the second along the normal offset. -/
structure Deck (m : ι→ℝ) (u b : Row ι ℝ) (L : Grid ι) (x y z : V ℝ) (k a : ℝ) : Prop where
  mass : ∀ i, 0<m i
  disjoint : Apart u
  axes : coordinates x y z
  flat : ∀ i j,(u i-u j) ⬝ᵥ z=0
  hX : L.Holds (angle u x)
  hY : L.Holds (angle u y)
  base : area L.o L.a L.c (angle u x) (angle u y)≠0
  first : Comb (angle u x) (angle u y) (angle (force m u) x) a 0
  rate : Comb (angle u x) (angle u y) (angle (force m u) y) 0 k
  tilt : aligned u b y z
  norm : x ⬝ᵥ x=1
  xy : x ⬝ᵥ y=0
  xz : x ⬝ᵥ z=0
  nz : z≠0
  distinct : a≠k

namespace Deck
variable (p : Deck m u b L x y z k a)
include p

lemma normal (i : ι) : force m u i ⬝ᵥ z=0 := by
  simp only [force,sum_dotProduct,smul_dotProduct,p.flat,smul_zero,Finset.sum_const_zero]

lemma fit : L.res u=0 := by
  rw [L.by_column]
  intro k
  apply p.hX.both p.hY (p:=x k) (r:=y k)
  intro i j
  have w := p.axes (u i-u j) (p.flat i j)
  simp only [sub_dotProduct] at w
  simpa only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,angle,add_comm,mul_comm]
    using congrFun w k

lemma norms (i j : ι) :
    let h := (u j-u i)
    let g := (force m u j-force m u i)
    let r := angle u x j-angle u x i
    let s := angle u y j-angle u y i
    (h ⬝ᵥ h)=r^2+s^2 ∧ g ⬝ᵥ h=(a*r)*r+(k*s)*s ∧
      g ⬝ᵥ g=(a*r)^2+(k*s)^2 := by
  have v : (force m u j-force m u i) ⬝ᵥ z=0 := by rw [sub_dotProduct,p.normal,p.normal,sub_self]
  have A := p.first j i
  have B := p.rate j i
  dsimp only
  simp only [angle] at A B
  refine ⟨(split_dot p.axes (p.flat j i)).trans ?_,(split_dot p.axes v).trans ?_,
    (split_dot p.axes v).trans ?_⟩ <;>
    simp only [angle,sq,sub_dotProduct,A,B,zero_mul,zero_add,add_zero]


lemma quadratic (t : ℝ) : regular (a+t) (0:ℝ) (k+t) := by
  rintro ⟨e,_,f⟩
  exact p.distinct (by linarith)

end Deck

end Wake
