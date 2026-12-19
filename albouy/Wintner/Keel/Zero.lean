module

public import Keel.Profile

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

variable (p : Frame m (site m u x) (site m u y) Z L)
variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include p u₀

lemma balance (w : g∈bins m u) :
    Loft.total (group m u) (bias m u Z B₁) (along u A₁) g = 0 := by
  have h := u₀.deck.entire u₀.fit (fit_y u₀.deck u₀.quiet) p.hX g w
  have j := p.lacks h
  rw [←Loom.piece,tapped m _ _ (stripe_even _ _ _)] at j
  unfold Loft.total Loft.strip
  conv_rhs => rw [←mul_zero (-3*portionY a k g),←j,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases s : group m u e=g
  · rw [ite_eq_left s,stripe,ite_eq_left (show tag m u e.1 e.2=g from s),←s]
    by_cases n : e.1=e.2
    · simp [along,tap,bias,n]
    rw [←(sizes u₀.deck n).2]
    simp only [bias,tap,along,base,stone,div_eq_mul_inv]
    ring
  rw [ite_eq_right s,stripe,ite_eq_right (show tag m u e.1 e.2≠g from s),mul_zero,mul_zero]

omit p u₀ in
lemma item (m : Label→ℝ) (u : Row Label ℝ) (X Y : Label→ℝ) (e : Slot) :
    bias m u X Y e * along u X e =
      m e.1*m e.2 * 3/(2*link m X X) *
      (X e.2-X e.1)^2 * (Y e.2-Y e.1)^2 * (base u e)⁻¹^5 := by
  simp only [bias,tap,along,div_eq_mul_inv]
  ring

lemma nonnegative (e : Slot) : 0≤bias m u A₁ B₁ e * along u A₁ e := by
  rw [item]
  by_cases n : e.1=e.2
  · simp [n]
  have j := positive u₀.deck n
  have d := p.positiveX
  have l := p.mass e.1
  have r := p.mass e.2
  positivity

end Keel
