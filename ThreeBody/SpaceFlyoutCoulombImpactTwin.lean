module

public import ThreeBody.SpaceFlyoutCoulombImpactWeightedPair

/-! # Two finite-order measurements at the same clock -/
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

def fieldPart (M : Masses) (f : ℝ → Triple3) (t : ℝ) := exterior M (f t)
def tidePart (M : Masses) (f : ℝ → Triple3) (t : ℝ) := innerMass M*Detection.effect M f t
def kineticPart (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  outerMass M*(‖deriv (jacobi M f) t‖^2/2)
def applied (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  outerMass M*⟪deriv (jacobi M f) t,force M f t⟫
def reach (M : Masses) (f : ℝ → Triple3) (t : ℝ) := ‖jacobi M f t‖
def swell (M : Masses) (f : ℝ → Triple3) (t : ℝ) := ⟪jacobi M f t,deriv (jacobi M f) t⟫

/-- Orders in the physical offset t−τ. No nondegeneracy conditions on either ray. -/
structure Twin (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (d : E)
    (D' : Set ℝ) (f' : ℝ → Triple3) (w : E) (τ : ℝ) : Prop where
  j : Sight M e D f τ d
  k : Sight M e D' f' τ w
  same : Nine (inertiaAt M f) τ (inertiaAt M f') τ
  position : Tendsto (fun t => (inertiaAt M f t-inertiaAt M f' t)/
    (lengthAt f t^2*(t-τ)^2)) (𝓝[≠] τ) (𝓝 0)
  velocity : Tendsto (fun t => (dilationAt M f t-dilationAt M f' t)/
    (lengthAt f t^2*(t-τ))) (𝓝[≠] τ) (𝓝 0)
  acceleration : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
    (lengthAt f t^2*(t-τ)^2)) (𝓝[≠] τ) (𝓝 0)

theorem twin_of_germ (j : Sight M e D f τ d) (k : Sight M e D' f' τ w)
    (he : inertiaAt M f =ᶠ[𝓝 τ] inertiaAt M f') : Twin M e D f d D' f' w τ := by
  refine ⟨j,k,j.nine_germ he,?_,?_,?_⟩
  · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [ht,sub_self,zero_div]
  · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [he.deriv.filter_mono nhdsWithin_le_nhds] with t ht
    simp only [dilationAt,ht,sub_self,zero_div]
  · apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
    filter_upwards [(sensor_agrees he).filter_mono nhdsWithin_le_nhds] with t ht
    simp only [ht,sub_self,zero_div]

lemma Site.kinetic_diff (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (kineticPart M f) (applied M f t) t := by
  filter_upwards [j.vicinity] with t ht
  obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
  have he : 0 < separation (f t) := lt_min (norm_pos_iff.mpr ha)
    (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb))
  convert! ((Ejection.spectator_law j.flight ht.1 he).norm_sq.div_const 2).const_mul
    (outerMass M) using 1
  rw [applied]
  ring

lemma Site.core_diff (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => innerMass M*pairing f u)
      (sensor (inertiaAt M f) t+fieldPart M f t+tidePart M f t-2*kineticPart M f t) t := by
  filter_upwards [j.arc.dw,j.measured] with t ht hu
  convert! ht.const_mul (innerMass M) using 1
  have hm : innerMass M*gm M=binding M :=
    (eq_div_iff (gm_pos M).ne').mp (Channel.mass_identity M).symm
  rw [hu,remainder,fieldPart,tidePart,kineticPart,exteriorDatum,←hm]
  linear_combination -2*Site.inner_energy M e f t

end Impact

end Tidal.LongRange

end ThreeBody.Space
