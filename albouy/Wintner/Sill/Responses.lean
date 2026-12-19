module

public import Sill.Conjugate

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
def carries (m X Y Z : ι→ℝ) (u : Row ι ℝ) (L : Grid ι) (P : ι→ι→ℝ) :=
  ∀ g∈bins m u, mixed g → ∀ r, L.Holds (flow m (diagonal (band m u X Z g r) P) Y)

lemma within (v : band m u X Z g r i j≠0) : tag m u i j=g ∧ slope X Z i j=r := by
  by_contra n
  simp [band,cell,n] at v

variable (d : Deck m u b L x y z k a) (e : Mirror m (site m u x) (site m u y) Z τ)
include d e
lemma motions (s : Separate m I q v u) (o : Gives m q u b)
    (t : ∀ᶠ t in atTop,leanOn (q t)) (q' : Quiet m u y) (j : mixed h) (n : h∈bins m u)
    (w : Z=rows m u h UX) :
    carries m AX AY Z u L (slope AX DX) ∧ carries m AX AY Z u L (slope AY DY) := by
  subst Z
  constructor
  · intro g l z' r
    obtain ⟨α,J,p,f⟩ := frequency d s o t z' l j n
    apply mirrored (around d) e (bands d e g r) _
      (masked d z' p f (q' _ n j) (pickPart α a k (1-portionY a k g)) r)
    intro i j v
    have q := (within v).1
    exact (Sill.separate d.distinct p.im (nontrivial d z' q).1 _
      (skew_mark d e z' q f)).symm
  · intro g l z' r
    obtain ⟨α,J,p,f⟩ := frequency d s o t z' l j n
    apply mirrored (around d) e (bands d e g r) _
      (masked d z' p f (q' _ n j) (pickPart α k a (portionY a k g)) r)
    intro i j v
    have q := (within v).1
    have h := (skew_mark d e z' q f).trans (add_comm _ _)
    exact (Sill.separate d.distinct.symm p.im (nontrivial d z' q).2 _ h).symm

end Sill
