module

public import ThreeBody.SpaceFlyoutReserveOrVisits
public import ThreeBody.SpatialKeplerCorrection

/-! # Uniform estimates for a phase clock allowing collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
/-- A future ray with a bounded pair, with no lower bound on the
pair length. Times are physical, including all binary contacts. -/
structure Leg (M : Masses) (f : ℝ → Triple3) where
  e : ℝ
  T : ℝ
  L : ℝ
  v : ℝ
  D : Set ℝ
  law : Flight M e D f
  tail : Tail M e L D f T v

lemma leg_of_outcome (H : Ejection.Journey M e D f) (i : Outcome D f) :
    ∃ g : Leg M f, g.e = e ∧ g.D = D := by
  obtain ⟨T,L,v,h⟩ := i.tail H
  exact ⟨⟨e,T,L,v,D,H.toFlight,h⟩,rfl,rfl⟩

/-- The instantaneous angular momentum and the radial pairing both vanish
at an internal collision, independently of the value of deriv f there. -/
def pairing (f : ℝ → Triple3) (t : ℝ) := ⟪pair (f t),pair (deriv f t)⟫

def gap (g : Leg M f) (t : ℝ) := clearance M g.L f t

namespace Leg
variable (g : Leg M f)

lemma late : ∀ᶠ t in atTop, g.T ≤ t := eventually_ge_atTop _

lemma inside (ht : g.T ≤ t) : t ∈ g.D := g.tail.future ht

lemma physical (ht : g.T ≤ t) : Physical M g.e f t := g.law.laws _ (g.inside ht)

lemma radius (ht : g.T ≤ t) : 0 < ‖jacobi M f t‖ :=
  g.tail.pos.trans (sub_pos.mp (g.tail.positive ht))

lemma separation_pos (ht : g.T ≤ t) : 0 < separation (f t) := g.tail.apart ht

lemma recedes : ∀ᶠ t in atTop, g.v/2*t ≤ gap g t := by
  filter_upwards [eventually_ge_atTop g.T,eventually_ge_atTop (2*g.T)] with t ht hw
  unfold gap clearance
  linarith only [g.tail.grows t ht,g.tail.far,mul_le_mul_of_nonneg_left hw g.tail.pace.le]

lemma scaled {X : Type} [NormedAddCommGroup X] {F : ℝ → X} {n : ℕ} (hc : 0 ≤ c)
    (he : ∀ᶠ t in atTop, ‖F t‖ ≤ c/(gap g t)^n) : Decay n F :=
  Decay.linear (g.recedes.and he) (div_pos g.tail.pace two_pos) hc

include g in
lemma receding : Tendsto (rho M f) atTop atTop := g.tail.farther

include g in
lemma pair_bound : Decay 0 (fun t => pair (f t)) :=
  limited (b:=g.L) (g.late.mono fun _ ht => (g.tail.short _ ht).le)

include g in
lemma distances : Decay 0 (lengthAt f) := g.pair_bound.norm

include g in
lemma velocity : Decay 0 (deriv (jacobi M f)) := by
  obtain ⟨_,hu,_⟩ := g.tail.velocity_limit g.law
  exact Decay.tendsto_bound hu

include g in
lemma spin_zero (hz : Tendsto (BoundedPair.turn f) atTop (𝓝 0)) : Decay 2 (BoundedPair.turn f) := by
  obtain ⟨J,hJ,h⟩ := g.tail.spin_limit g.law
  have he := tendsto_nhds_unique hJ hz
  subst J
  apply g.scaled (BoundedPair.angularCost_pos M g.tail.pos g.tail.pace).le
  filter_upwards [g.late] with t ht
  simpa only [zero_sub,norm_neg,gap] using h t ht

lemma pair_rate (ht : g.T ≤ t) :
    lengthAt f t * ‖pair (deriv f t)‖^2 ≤
      BoundedPair.allowance M g.e g.L (gap g g.T) := by
  have hg : gap g g.T ≤ gap g t := by
    unfold gap clearance
    linarith only [g.tail.grows t ht,mul_nonneg g.tail.pace.le (sub_nonneg.mpr ht)]
  exact BoundedPair.amount (g.physical ht) (g.tail.positive le_rfl) (hg.trans (g.tail.clear ht))
    (g.tail.short t ht).le

include g in
lemma pairs : Decay 0 (fun t => lengthAt f t * ‖pair (deriv f t)‖) := by
  let C := BoundedPair.allowance M g.e g.L (gap g g.T)
  apply limited (b:=√(g.L*C))
  filter_upwards [g.late] with t ht
  have h₁ : lengthAt f t ≤ g.L := (g.tail.short _ ht).le
  have h₂ : 0 ≤ lengthAt f t := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg h₂ (norm_nonneg _))]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,sq,mul_assoc]
  exact mul_le_mul h₁ (g.pair_rate ht) (mul_nonneg h₂ (sq_nonneg _)) g.tail.pos.le

include g in
lemma radial_pairing : Decay 0 (pairing f) := by
  apply g.pairs.dom
  filter_upwards with t
  have hp : 0 ≤ lengthAt f t := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hp (norm_nonneg _)),Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

end Leg

end RadialPhase
end Tidal

end ThreeBody.Space
