module

public import ThreeBody.SpaceFlyoutCoulombRulers

/-! # Physical content of the five cases of persistent expansion -/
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

open Drifting.Remote (sight)

/-- One distinguished label, possibly after a cyclic relabeling. -/
def Named (M : Masses) (f : ℝ → Triple3) (a : ℝ)
    (P : Masses → (ℝ → Triple3) → Prop) : Prop :=
  (a = M.m₁ ∧ P M f) ∨ (a = M.m₂ ∧ P (masses M) (rot f)) ∨
    (a = M.m₃ ∧ P (masses (masses M)) (rot (rot f)))

lemma Named.unshift {P : Masses → (ℝ → Triple3) → Prop}
    (h : Named (masses M) (rot f) a P) : Named M f a P := by
  rcases h with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exact Or.inl h

def AllEdges (f : ℝ → Triple3) (P : (ℝ → Triple3) → Prop) :=
  P f ∧ P (rot f) ∧ P (rot (rot f))

lemma AllEdges.unshift {P : (ℝ → Triple3) → Prop} (h : AllEdges (rot f) P) :
    AllEdges f P := ⟨h.2.2,h.1,h.2.1⟩

/-- The pair stays bounded, allowing collisions and a rectilinear limit. -/
def Binary (D : Set ℝ) (M : Masses) (f : ℝ → Triple3) :=
  Outcome D f ∧ ∃ X W B U, Repeats f X ∧ 0 < ‖W‖ ∧
    Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧ Offset M f W B ∧
    Tendsto (BoundedPair.turn f) atTop (𝓝 U)

/-- One body separates at positive speed while the inner edge grows parabolically. -/
def OpenPair (D : Set ℝ) (M : Masses) (f : ℝ → Triple3) :=
  Ejected D f ∧ Marginal M f ∧ ∃ W : E, 0 < ‖W‖ ∧
    Tendsto (deriv (jacobi M f)) atTop (𝓝 W) ∧
    Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 W)

/-- The exterior motion is parabolic, with a fixed direction and a bounded inner pair. -/
def SlowBinary (M : Masses) (f : ℝ → Triple3) :=
  Shows f .tight ∧ Tendsto (rho M f) atTop atTop ∧
    Tendsto (deriv (jacobi M f)) atTop (𝓝 0) ∧
    Tendsto (fun t => rho M f t^3/t^2) atTop (𝓝 (9/2*Detection.gravity M)) ∧
    ∃ d : E, ‖d‖ = 1 ∧ Tendsto (sight M f) atTop (𝓝 d) ∧
      Tendsto (fun t => √(rho M f t) • deriv (jacobi M f) t)
        atTop (𝓝 (√(2*Detection.gravity M) • d))

/-- A strong description obtained in addition to the edge-based test. -/
def Facts (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Mode → Prop
  | .hyperbolic => 0 < e ∧ AllEdges f Separate
  | .parabolic => e = 0 ∧ AllEdges f (fun g => RelativeVelocity g 0) ∧
      (∃ b > 0, ∀ᶠ t in atTop, b*radiusAt M f t ≤ lengthAt f t ∧
        b*radiusAt M f t ≤ separation (f t)) ∧
      (∃ a > 0, Tendsto (fun t => radiusAt M f t^3/t^2) atTop (𝓝 a))
  | .hyperbolicElliptic a => Named M f a (Binary D)
  | .hyperbolicParabolic a => 0 < e ∧ Named M f a (OpenPair D)
  | .parabolicElliptic a => e < 0 ∧ Named M f a SlowBinary
  | _ => False

structure Report (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (m : Mode) : Prop where
  edges : Distances M f m
  trace : UnboundedTrace M (inertiaAt M f) m
  facts : Facts M e D f m

lemma UnboundedTrace.unshift (h : UnboundedTrace (masses M) p m) : UnboundedTrace M p m := by
  cases h with
  | fast hh =>
    rw [FastMark,shape_cycle] at hh
    exact .fast hh
  | slow hh =>
    rw [SlowMark,shape_cycle] at hh
    exact .slow hh
  | bound h hh => exact .bound h.unshift hh
  | mixed h hh => exact .mixed h.unshift hh
  | drift h hh => exact .drift h.unshift hh

lemma Report.unshift (h : Report (masses M) e D (rot f) m) : Report M e D f m := by
  have hu := h.trace
  rw [cycle_trace] at hu
  refine ⟨h.edges.unshift,hu.unshift,?_⟩
  have hf := h.facts
  cases m with
  | confined | oscillatory => exact hf
  | parabolic =>
    obtain ⟨hz,ha,⟨b,hb,hb'⟩,hg⟩ := hf
    have hu : radiusAt (masses M) (rot f) = radiusAt M f := by
      funext t
      rw [radiusAt,cycle_trace]; rfl
    simp only [hu] at hg hb'
    refine ⟨hz,ha.unshift,⟨b,hb,?_⟩,hg⟩
    filter_upwards [hb'] with t ht
    rw [Forward.split_sep,le_min_iff] at ht ⊢
    exact ⟨ht.2.2,ht.1,ht.2.1⟩
  | hyperbolic => exact ⟨hf.1,hf.2.unshift⟩
  | hyperbolicElliptic a => exact Named.unshift hf
  | hyperbolicParabolic a | parabolicElliptic a => exact ⟨hf.1,hf.2.unshift⟩

end Inertia

end Tidal.LongRange

end ThreeBody.Space
