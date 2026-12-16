module

public import ThreeBody.SpaceFlyoutCoulombImpactRunAcceleration

/-! # Departure estimates on any ordinary initial segment -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
structure Shot (s : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  sign : Sign s
  path : MaximalFlight body start (kick s) D f

namespace Shot
variable (j : Shot s D f)
include j


lemma future : Forward body (body.energyOf start (kick s)) D f := forward j.sign j.path

lemma in_domain (ht : 0 ≤ t) : t ∈ D := j.future.full ht

lemma inline (ht : 0 ≤ t) : Inline (f t) :=
  Ejection.Line.fixed j.path (on_line s).1 (on_line s).2 (j.in_domain ht)

lemma physical (ht : 0 ≤ t) : Physical body (body.energyOf start (kick s)) f t :=
  j.path.flight.laws _ (j.in_domain ht)

lemma cont (t : ℝ) : ContinuousOn f (Icc 0 t) :=
  fun _ h => (j.physical h.1).cont.continuousWithinAt

lemma smooth (ht : 0 ≤ t) (ho : ok (f t)) :
    HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (body.accel (f t)) t := by
  obtain ⟨_,hf,ha⟩ := (j.physical ht).regular (regular ho)
  exact ⟨hf.hasDerivAt,ha⟩

lemma speeds (h : ∀ u ∈ Icc 0 t, ok (f u)) : ContinuousOn (deriv f) (Icc 0 t) :=
  fun _ hu => (j.smooth hu.1 (h _ hu)).2.continuousAt.continuousWithinAt

lemma span (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, ok (f u)) :
    ab (f t)+bc (f t) ≤ 3 := by
  have hh : lin 1 1 (f t) ≤ lin 1 1 (f 0) := by
    apply inward (q:=fun u => lin 1 1 (deriv f u)) ht
      ((continuous_lin 1 1).comp_continuousOn (j.cont t))
      ((continuous_lin 1 1).comp_continuousOn (j.speeds h))
    · rw [j.path.velocity.deriv,lin_kick]
      ring
    · intro u hu
      exact derivative _ _ (j.smooth hu.1.le (h _ (Ioo_subset_Icc_self hu))).1
    intro u hu
    have ho := h _ (Ioo_subset_Icc_self hu)
    exact ⟨_,derivative _ _ (j.smooth hu.1.le ho).2,span_accel (j.inline hu.1.le) ho⟩
  rw [j.path.position,lin_start] at hh
  norm_num [lin] at hh
  exact hh

lemma tilt (ht : 0 ≤ t) (h : ∀ u ∈ Icc 0 t, ok (f u)) :
    300*t ≤ lin s (-2*s) (f t) := by
  have hb : lin s (-2*s) (deriv f 0)=300 := by
    rw [j.path.velocity.deriv,lin_kick]
    rcases j.sign with rfl|rfl <;> norm_num
  rw [←hb]
  apply outward (q:=fun u => lin s (-2*s) (deriv f u)) ht
    ((continuous_lin _ _).comp_continuousOn (j.cont t))
    ((continuous_lin _ _).comp_continuousOn (j.speeds h))
  · rw [Function.comp_apply,j.path.position,lin_start]
    ring
  · rw [hb]; norm_num
  · intro u hu
    exact derivative _ _ (j.smooth hu.1.le (h _ (Ioo_subset_Icc_self hu))).1
  intro u hu hu'
  have ho := h _ (Ioo_subset_Icc_self hu)
  refine ⟨_,derivative _ _ (j.smooth hu.1.le ho).2,?_⟩
  rw [tilt_accel s (j.inline hu.1.le) ho]
  exact mul_nonneg (boost_pos ho.1 ho.2).le hu'

end Shot

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
