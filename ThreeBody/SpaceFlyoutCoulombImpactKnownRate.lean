module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownSymmetric

/-! # The third coefficient equals the ordinary derivative of inertia -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

lemma paired_derivative (H : MaximalFlight M Q V D f)
    (hs : s∈D) (hb : lengthAt f s=0) :
    term (chart (inertiaAt M f) s) 3=deriv (inertiaAt M f) s := by
  obtain ⟨_,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨_,_,hL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  rw [observed j hL H (regular_launch H) (by decide : 3≤20)]
  change 2*(outerMass M*‖jacobi M f s‖^2)*(⟪jacobi M f s,deriv (jacobi M f) s⟫ /
    ‖jacobi M f s‖^2)=_
  have h := j.expansion
  unfold dilationAt at h
  have : ‖jacobi M f s‖≠0 := j.radius_pos.ne'
  field_simp
  linarith only [h]

theorem third_row (H : MaximalFlight M Q V D f)
    (hs : s∈D) (hb : ¬Sundman.ordinary (f s)) :
    term (chart (inertiaAt M f) s) 3=deriv (inertiaAt M f) s := by
  have e₀ (N : Masses) (v : ℝ → Triple3) :
      inertiaAt (Ejection.Cycle.masses N) (Ejection.Cycle.next v)=inertiaAt N v :=
    funext fun _ => Ejection.Cycle.spread _ _
  obtain ⟨_,⟨h₀,_⟩|⟨h₀,_⟩|⟨h₀,_⟩⟩ := (hit_iff (M:=M)).mp hb
  · exact paired_derivative H hs (collision_gap h₀)
  · rw [←e₀ M f]
    exact paired_derivative (cycle_maximal H) hs (collision_gap h₀)
  rw [←e₀ M f,←e₀ (Ejection.Cycle.masses M) (Ejection.Cycle.next f)]
  exact paired_derivative (cycle_maximal (cycle_maximal H)) hs (collision_gap h₀)

/-- A moving size graph at the contact. -/
def MovingOrder (M : Masses) (n : ℕ) : Prop :=
  ∀ {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3} {t : ℝ},
    MaximalFlight M Q V D f → t∈D → ¬Sundman.ordinary (f t) →
    deriv (inertiaAt M f) t≠0 → Alternatives.Identifies n M Q V D f t

theorem moving_upper (M : Masses) (hn : 19≤n) : MovingOrder M n := by
  intro Q V D f t H ht hb hp Q' V' D' f' K
  refine ⟨fun h => ?_,fun he => chart_record (he.record H K) H ht n⟩
  have hh := slope_orbit H ht hb (by rwa [third_row H ht hb]) K
  exact hh.mp ⟨h.1,h.2.mono hn⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
