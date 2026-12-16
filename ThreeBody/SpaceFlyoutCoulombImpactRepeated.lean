module

public import ThreeBody.SpaceFlyoutCoulombImpactLabelsThree

/-! # Choosing three late collisions in any recurring escaping binary -/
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
lemma large_reading (H : MaximalFlight M Q V D f) (ho : Outcome D f) :
    Tendsto (inertiaAt M f) atTop atTop := by
  obtain ⟨a,ha,h⟩ := (Inertia.bound_mark H ho).rate
  unfold Inertia.Quadratic at h
  apply (h.pos_mul_atTop ha (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [div_mul_cancel₀ _ (sq_pos_of_pos ht).ne']

lemma next_site (H : MaximalFlight M Q V D f) (ho : Outcome D f) (hc : Contacts f)
    (T r : ℝ) : ∃ t > T, Site M (M.energyOf Q V) D f t ∧ r < inertiaAt M f t := by
  obtain ⟨m,_,_,ht,_⟩ := ho.1
  obtain ⟨t,hz,hb,hs,hr⟩ := (show ∃ᶠ t in atTop, lengthAt f t=0 from hc).and_eventually
    ((eventually_ge_atTop m).and ((eventually_gt_atTop T).and
      ((large_reading H ho).eventually (eventually_gt_atTop r)))) |>.exists
  exact ⟨t,hs,⟨H.flight,ht hb,hz⟩,hr⟩

theorem repeated (H : MaximalFlight M Q V D f) (ho : Outcome D f) (hc : Contacts f) (T : ℝ) :
    ∃ s t u, T<s ∧ s<t ∧ t<u ∧ s ∈ D ∧ t ∈ D ∧ u ∈ D ∧
      inertiaAt M f s < inertiaAt M f t ∧ inertiaAt M f t < inertiaAt M f u ∧
      Three (inertiaAt M f) s t u (signature M) (M.energyOf Q V)
        (√(marker M)) (spinSquare M Q V) := by
  obtain ⟨s,hs,h₁,_⟩ := next_site H ho hc T 0
  obtain ⟨t,ht,h₂,ht'⟩ := next_site H ho hc s (inertiaAt M f s)
  obtain ⟨u,hu,h₃,hu'⟩ := next_site H ho hc t (inertiaAt M f t)
  refine ⟨s,t,u,hs,ht,hu,h₁.here,h₂.here,h₃.here,ht',hu',?_⟩
  apply (three H h₁.here h₂.here h₃.here ht'.ne (ht'.trans hu').ne hu'.ne
    (EventuallyEq.rfl (f:=inertiaAt M f)) EventuallyEq.rfl EventuallyEq.rfl).mpr
  exact ⟨rfl,rfl,M.m₁,⟨M,Inertia.self M,rfl,rfl,rfl⟩,Or.inl ⟨h₁.same,rfl⟩,
    Or.inl ⟨h₂.same,rfl⟩,Or.inl ⟨h₃.same,rfl⟩⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
