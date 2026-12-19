module

public import Shadow.Reflect

@[expose] public section
noncomputable section
namespace Shadow
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {b₁ c : ℝ} {k : ℝ}

open Sail

local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

open Ridge
variable {τ : Equiv.Perm ι} (p : Crown.Frame m u b x y z k)
variable (a : Crown.Pairing m u x y k τ)

def mirrorOf (τ : Equiv.Perm ι) (x : V ℝ) (b : Row ι ℝ) (o : ι) : Row ι ℝ :=
  let c := b o-move x false (b (τ o))
  Four.image τ x false (c-(c ⬝ᵥ x) • x) b

namespace Motion
variable (o : ι)
local notation "B" => mirrorOf τ x b o

include p a in
lemma first_match (i : ι) : B i ⬝ᵥ z=b i ⬝ᵥ z := by
  have t := p.tilt i o
  rw [a.sign i o,←p.tilt] at t
  unfold angle at t
  dsimp only [mirrorOf,Four.image]
  rw [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,p.xz,mul_zero,
    sub_zero,sub_dotProduct,Crown.shadow _ _ p.xz,Crown.shadow _ _ p.xz]
  linarith

include p in
lemma horizontal (i : ι) : B i ⬝ᵥ x=b (τ i) ⬝ᵥ x := by
  dsimp only [mirrorOf,Four.image]
  rw [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,p.norm,mul_one,sub_self,
    zero_add,Crown.even _ p.norm]

include p in
lemma vertical (i : ι) : B i ⬝ᵥ y=b o ⬝ᵥ y + b (τ o) ⬝ᵥ y - b (τ i) ⬝ᵥ y := by
  dsimp only [mirrorOf,Four.image]
  rw [add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul,p.xy,mul_zero,
    sub_zero,sub_dotProduct,Crown.shadow _ _ p.xy,Crown.shadow _ _ p.xy]
  ring

include p a in
lemma trajectory (s : Separate m I q v u) (e : ∀ᶠ t in atTop,leanOn (q t))
    (l : Gives m q u b) : ∃ q' v', Duo m I q v q' v' u b B :=
  duo o _ s l e a.mass (a.link p)

end Motion

end Shadow
