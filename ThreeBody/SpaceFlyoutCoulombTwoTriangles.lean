module

public import ThreeBody.SpaceFlyoutCoulombRecoveredWave
public import ThreeBody.SpatialPassageMeasured
public import ThreeBody.SpatialPassageApses

/-! # Witnesses of the inverse result for both right triangles and their 18-dimensional boxes -/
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

lemma outcome_of_ring (hr : Detection.Hyperbolic M D f) : Outcome D f := by
  obtain ⟨T,a,b,c,g,hc,hg⟩ := hr
  have hb := g.lower.trans_le ((g.pairBounds T le_rfl).1.trans (g.pairBounds T le_rfl).2)
  refine ⟨⟨max T (2*b/c),c/2,by positivity,
    (Ici_subset_Ici.mpr (le_max_left _ _)).trans g.domain,?_⟩,T,b,hb,
    fun _ ht => (g.pairBounds _ ht).2⟩
  intro t ht
  obtain ⟨hu,hv⟩ := max_le_iff.mp ht
  have hv' := (div_le_iff₀ hc).mp hv
  have hz : innerRadius (f t) ≤ b := (g.pairBounds _ hu).2
  have ha : c*t ≤ outerRadius M (f t) := hg _ hu
  linarith only [hz,hv',ha,(abs_le.mp (Ejection.near_pair M (f t))).1]

lemma nonround (g : Passage.Comparison M f X Y W T)
    (hs : ¬ Passage.speedLimit f .BC) : ∃ s t, ‖X s‖ ≠ ‖X t‖ := by
  by_contra! h
  have hg : ∀ t, ⟪X t,Y t⟫ = 0 := by
    intro t
    have hx : (fun u => ‖X u‖^2) = fun _ => ‖X 0‖^2 :=
      funext fun u => by rw [h u 0]
    have hd := (g.law.velocity t).norm_sq
    rw [hx] at hd
    exact (mul_eq_zero.mp (hd.unique (hasDerivAt_const t _))).resolve_left two_ne_zero
  have hy (t : ℝ) : ‖Y t‖ = √(gm M/‖X 0‖) := by
    have hv := Passage.turning_rate g t
    rw [show (fun u => ⟪X u,Y u⟫) = fun _ => 0 from funext hg,h t 0] at hv
    rw [←sub_eq_zero.mp (hv.unique (hasDerivAt_const t _)),Real.sqrt_sq (norm_nonneg _)]
  have hr := (Passage.asymptotic g .BC).add_const (√(gm M/‖X 0‖))
  rw [zero_add] at hr
  apply hs
  refine ⟨_,hr.congr fun t => ?_⟩
  rw [Passage.model,hy t,sub_add_cancel]

/-- Works for any flight with the measured speed recurrence. -/
theorem measured {lo hi : ℝ} (m : Passage.Measured M r lo hi Q V f)
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) :
    ¬ Level h p ∧ (∀ e, Energy h p e ↔ e=M.energyOf Q V) ∧
    ∃ X, Repeats f X ∧ ∀ q, PeriodicFit h p q ↔ q = wave M X := by
  obtain ⟨X,Y,W,T,g,_⟩ := m.repeated
  have hx : Repeats f X := RadialPhase.repeat_ellipse
    (M:=M) (Y:=Y) ⟨⟨_,g.law⟩,g.position⟩
  exact launch m.maximal (subset_univ _) (outcome_of_ring m.scattering.escape.hyperbolic)
    (nonconstant hx (nonround g (m.variable_speed .BC))) hh ha

end Echo

end Tidal.LongRange

end ThreeBody.Space
