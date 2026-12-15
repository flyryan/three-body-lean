module

public import ThreeBody.SpaceFlyoutCoulombCalibration

/-! # Cyclic relabelling and recovery of the singled-out mass -/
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


/-- Three choices for body A. -/
def Listed (M N : Masses) : Prop := N = M ∨ N = masses M ∨ N = masses (masses M)

lemma self (M : Masses) : Listed M M := Or.inl rfl

lemma Listed.kappa_eq (h : Listed M N) : kappa N = kappa M := by
  rcases h with rfl|rfl|rfl
  · rfl
  · exact shape_cycle _
  rw [shape_cycle,shape_cycle]

lemma Listed.turn (h : Listed M N) : Listed (masses M) N := by
  rcases h with rfl|rfl|rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl
  exact Or.inr (Or.inl rfl)

lemma Listed.unshift (h : Listed (masses M) N) : Listed M N := by
  rcases h with rfl|rfl|rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  exact Or.inl rfl

lemma Listed.relative (h : Listed M N) (k : Listed M N') : Listed N N' := by
  rcases h with rfl|rfl|rfl
  · exact k
  · exact k.turn
  exact k.turn.turn

lemma Listed.marker_label (h : Listed M N) :
    marker M = marker N ↔ M.m₁ = N.m₁ := by
  rcases h with rfl|rfl|rfl
  · exact iff_of_true rfl rfl
  · exact marker_cycle M
  exact marker_twice M

lemma Listed.signature_label (h : Listed M N) :
    signature M = signature N ↔ M.m₁ = N.m₁ := by
  rcases h with rfl|rfl|rfl
  · exact iff_of_true rfl rfl
  · exact signature_cycle M
  exact signature_twice M

lemma Listed.marker_lt (h : Listed M N) : marker N < kappa M ^ 2 :=
  h.kappa_eq ▸ Inertia.marker_lt N

/-- Tags use the actual outsider mass to allow repeated input masses. -/
inductive Mode where
  | confined
  | oscillatory
  | hyperbolic
  | parabolic
  | hyperbolicElliptic (mass : ℝ)
  | hyperbolicParabolic (mass : ℝ)
  | parabolicElliptic (mass : ℝ)

inductive UnboundedTrace (M : Masses) (p : ℝ → ℝ) : Mode → Prop where
  | fast : FastMark M p → UnboundedTrace M p .hyperbolic
  | slow : SlowMark M p → UnboundedTrace M p .parabolic
  | bound {N : Masses} : Listed M N → BoundMark N p → UnboundedTrace M p (.hyperbolicElliptic N.m₁)
  | mixed {N : Masses} : Listed M N → MixedMark N p → UnboundedTrace M p (.hyperbolicParabolic N.m₁)
  | drift {N : Masses} : Listed M N → DriftMark N p → UnboundedTrace M p (.parabolicElliptic N.m₁)

end Inertia

end Tidal.LongRange

end ThreeBody.Space
