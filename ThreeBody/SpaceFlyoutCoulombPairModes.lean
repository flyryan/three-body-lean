module

public import ThreeBody.SpaceFlyoutCoulombEnergyRead

/-! # Both speeds of escape feed the inverse theorem -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

lemma of_outcome (H : Flight M e D f) (hd : Ici 0 ⊆ D) (h : Outcome D f)
    (hs : Tendsto (deriv (jacobi M f)) atTop (𝓝 W)) : Apart M e D f W := by
  obtain ⟨⟨T,c,hc,_,ht⟩,u,b,hb,hu⟩ := h
  exact ⟨H,hd,⟨b,hb,eventually_atTop.2 ⟨u,hu⟩⟩,
    tendsto_atTop_mono' _ (eventually_atTop.2 ⟨T,ht⟩) (tendsto_id.const_mul_atTop hc),hs⟩

theorem linear (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D) (h : Outcome D f) :
    ∃ W X, 0 < ‖W‖ ∧ Apart M (M.energyOf Q V) D f W ∧ Repeats f X := by
  obtain ⟨X,W,_,_,hx,hw,hv,_⟩ := universal H h
  exact ⟨W,X,hw,of_outcome H.flight hd h hv,hx⟩

theorem slow (H : Flight M e D f) (hd : Ici 0 ⊆ D)
    (h : Inertia.SlowBinary M f) : Apart M e D f 0 := by
  obtain ⟨b,hb⟩ := h.1
  refine ⟨H,hd,⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hb.mono fun _ ht => ht.trans (le_max_right _ _)⟩,?_,h.2.2.1⟩
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-b) h.2.1)
  filter_upwards [hb] with t ht
  have hu : innerRadius (f t) ≤ b := ht
  change outerRadius M (f t) + -b ≤ separation (f t)
  linarith only [hu,(abs_le.mp (Ejection.near_pair M (f t))).1]

/-- The continuous scalar history of the inner pair, in its natural mass units. -/
def signal (M : Masses) (f : ℝ → Triple3) (t : ℝ) := √(innerMass M) * lengthAt f t

lemma signal_nonneg (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    0 ≤ signal M f t := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

lemma signal_sq (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    signal M f t ^ 2 = inside M f t :=
  (congrArg (· ^ 2) (inside_root M f t).symm).trans (Real.sq_sqrt (inside_nonneg _ _ _))

lemma root_difference (ha : 0 ≤ a) (hb : 0 ≤ b) : |a-b| ≤ √|a^2-b^2| := by
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _),sq_abs]
  rcases le_total b a with h|h
  · exact le_trans (by nlinarith only [mul_nonneg hb (sub_nonneg.mpr h)]) (le_abs_self _)
  · exact le_trans (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr h)]) (neg_le_abs _)

lemma signal_compares
    (hp : Tendsto (fun t => inside M f t-inside N f' t) atTop (𝓝 0)) :
    Tendsto (fun t => signal M f t-signal N f' t) atTop (𝓝 0) := by
  have hl := hp.abs.sqrt
  rw [abs_zero,Real.sqrt_zero] at hl
  refine squeeze_zero_norm' (Eventually.of_forall fun t => ?_) hl
  rw [Real.norm_eq_abs,←signal_sq,←signal_sq]
  exact root_difference (signal_nonneg _ _ _) (signal_nonneg _ _ _)

end Echo

end Tidal.LongRange

end ThreeBody.Space
