module

public import ThreeBody.SpaceFlyoutCoulombImpactBend

/-! # Pulling at the two displaced masses -/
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
def bent (M : Masses) (f : ℝ → Triple3) (a t : ℝ) :=
  bend (-jacobi M f t) (rayAt f t) (a*lengthAt f t)

def correction (M : Masses) (f : ℝ → Triple3) (a t : ℝ) :=
  pull (-jacobi M f t)-(a*lengthAt f t) • stretch (-jacobi M f t) (rayAt f t)+
    (a*lengthAt f t)^2 • bent M f a t

lemma Sight.bent_limit (j : Sight M e D f τ d) (a : ℝ) :
    Tendsto (bent M f a) (𝓝[≠] τ) (𝓝 (bend (-jacobi M f τ) d 0)) := by
  have hw := j.length_zero.const_mul a
  rw [mul_zero] at hw
  exact bend_tendsto (by rw [norm_neg]; exact j.radius_pos)
    ((Ejection.spectator_diff j.law j.separate).continuousAt.tendsto.neg.mono_left
      nhdsWithin_le_nhds) j.ray hw

lemma Site.pulled (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, pull ((f t).2.1-(f t).1)=correction M f (-Flyout.right M) t ∧
      pull ((f t).2.2-(f t).1)=correction M f (Flyout.left M) t := by
  have hp := (Ejection.spectator_diff j.law j.separate).continuousAt.norm.eventually
    (lt_mem_nhds j.radius_pos)
  filter_upwards [j.vicinity,mem_nhdsWithin_of_mem_nhds hp] with t ht hr
  have hx : 0 < ‖-jacobi M f t‖ := by rw [norm_neg];exact hr
  have hh (a : ℝ) (w : E) (hw : 0 < ‖w‖) (he : w = -jacobi M f t+a • pair (f t)) :
      pull w=correction M f a t := by
    have he' : w = -jacobi M f t+(a*lengthAt f t) • rayAt f t := by
      rw [mul_smul,rayAt,smul_inv_smul₀ ht.2.2.2.ne',he]
    rw [he'] at hw ⊢
    exact bend_exact hx (ray_norm ht.2.2.2) hw
  obtain ⟨ha,_,hc⟩ := (ordinary_edges _).mp ht.2.2.1
  constructor
  · apply hh _ _ (norm_pos_iff.mpr ha)
    rw [←neg_sub (f t).1 (f t).2.1,Flyout.first,neg_add,neg_smul]
    rfl
  apply hh _ _ (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hc))
  rw [←neg_sub (f t).1 (f t).2.2,Flyout.second,neg_add,neg_smul,neg_neg]
  rfl

end Impact

end Tidal.LongRange

end ThreeBody.Space
