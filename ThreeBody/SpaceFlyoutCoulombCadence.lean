module

public import ThreeBody.SpaceFlyoutCoulombNoisy

/-! # One observation per unit time with unknown bounded timestamp jitter -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

/-- Zero-order hold of a numerical stream. Values for t<0 have no effect. -/
def hold (a : ℕ → ℝ) (t : ℝ) := a ⌊t⌋₊

def FromSamples (M : Masses) (a : ℕ → ℝ) (m : Mode) := Reading M (hold a) m

theorem jitter {v : ℕ → ℝ} (h : ∀ᶠ n in atTop, |v n - n| ≤ K) :
    ∀ᶠ t in atTop, |hold v t - t| ≤ K+1 := by
  filter_upwards [tendsto_nat_floor_atTop.eventually h,
    eventually_ge_atTop (0:ℝ)] with t ht hp
  have hi := Nat.floor_le hp
  have hu := Nat.lt_floor_add_one t
  change |v ⌊t⌋₊ - (⌊t⌋₊ : ℝ)| ≤ K at ht
  unfold hold
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

lemma stream {a v : ℕ → ℝ} (hk : 0 ≤ K)
    (ht : ∀ᶠ n in atTop, |v n - n| ≤ K)
    (hc : ∀ᶠ n in atTop, |a n-p (v n)| ≤ K*(1+√(p (v n)))) :
    Sample p (hold a) (hold v) (K+1) := by
  refine ⟨by positivity,jitter ht,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop (α:=ℝ)).eventually hc] with t hh
  exact hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity))

variable (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
include H hd

theorem cadence {a v : ℕ → ℝ} (hk : 0 ≤ K)
    (ht : ∀ᶠ n in atTop, |v n - n| ≤ K)
    (hc : ∀ᶠ n in atTop, |a n-inertiaAt M f (v n)| ≤ K*(1+radiusAt M f (v n))) :
    (∃! m, FromSamples M a m) ∧ (∀ m, FromSamples M a m ↔ Fate M f m) ∧
    (∀ m, FromSamples M a m → Detail M (M.energyOf Q V) D f m) :=
  robust H hd (stream hk ht hc)

/-- A canonical discrete experiment. At each nonnegative integer read just
the integer part of the square root of the centered inertia.
The decoder is independent of Q, V and the unobserved fractional parts. -/
theorem integer_scale {a : ℕ → ℕ}
    (ha : ∀ᶠ n in atTop, a n = ⌊radiusAt M f n⌋₊) :
    let row := fun n => (a n : ℝ)^2
    (∃! m, FromSamples M row m) ∧ (∀ m, FromSamples M row m ↔ Fate M f m) ∧
    (∀ m, FromSamples M row m → Detail M (M.energyOf Q V) D f m) := by
  apply cadence H hd (v:=fun n => n) (by norm_num : (0:ℝ) ≤ 1^2+2*1)
  · exact Eventually.of_forall (fun _ => by norm_num)
  filter_upwards [ha] with n hn
  apply Sample.square_error (inertia_nonneg _ _ _)
  rw [hn]
  change |(⌊radiusAt M f n⌋₊ : ℝ) - radiusAt M f n| ≤ 1
  have hl : (⌊radiusAt M f n⌋₊ : ℝ) ≤ radiusAt M f n :=
    Nat.floor_le (Real.sqrt_nonneg _)
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (radiusAt M f n)],by linarith⟩

end Inertia

end Tidal.LongRange

end ThreeBody.Space
