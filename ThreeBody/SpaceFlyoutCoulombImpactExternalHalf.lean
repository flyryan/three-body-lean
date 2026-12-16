module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfNormalized
public import ThreeBody.SpaceFlyoutCoulombImpactBendRate
public import ThreeBody.SpaceFlyoutCoulombImpactExteriorCubic

/-! # One more term in the kinetic energy of the spectator -/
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

lemma Arc.clock_defect (j : Arc κ α τ ρ ν ψ) (hf : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7)) :
    Tendsto (fun t => ((t-τ)^2-2/(9*κ)*ρ t^3)/(ρ t^2*(t-τ))) (𝓝[≠] τ) (𝓝 0) := by
  have hp := j.mu
  have hh := (j.weighted_normalized hf (h:=α/(10*κ)) (by field_simp)).cube.higher.expansion.value
  have hz := (hh.mul j.second_small).const_mul (2/(9*κ))
  rw [mul_zero,mul_zero] at hz
  apply hz.congr'
  filter_upwards [j.gap,self_mem_nhdsWithin] with t ht hu
  have he := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp

theorem Sight.outer_half (j : Sight M e D f τ d) :
    Tendsto (fun t => (‖deriv (jacobi M f) t‖^2/2-‖deriv (jacobi M f) τ‖^2/2 -
      ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫*(t-τ)-
      workRate M (jacobi M f τ) (deriv (jacobi M f) τ)/(9*gm M)*lengthAt f t^3)/
      (lengthAt f t^2*(t-τ))) (𝓝[≠] τ) (𝓝 ((3/7)*(innerMass M*
        (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/2))/outerMass M)) := by
  have hc : ContinuousAt (fun t => ‖deriv (jacobi M f) t‖^2/2) τ :=
    ((Ejection.spectator_law j.flight j.here j.separate).continuousAt.norm.pow 2).div_const 2
  have hr : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ‖deriv (jacobi M f) u‖^2/2)
      ⟪deriv (jacobi M f) t,Ejection.force M f t⟫ t := by
    filter_upwards [j.vicinity] with t ht
    obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
    have he : 0 < separation (f t) := lt_min (norm_pos_iff.mpr ha)
      (norm_pos_iff.mpr (by rw [←neg_sub];exact neg_ne_zero.mpr hb))
    convert! (Ejection.spectator_law j.flight ht.1 he).norm_sq.div_const 2 using 1
    ring
  let l := ⟪deriv (jacobi M f) τ,Ejection.force M f τ⟫
  let z := workRate M (jacobi M f τ) (deriv (jacobi M f) τ)
  let p (t : ℝ) := ‖deriv (jacobi M f) t‖^2/2-‖deriv (jacobi M f) τ‖^2/2-l*(t-τ)-z/2*(t-τ)^2
  have hz : Tendsto p (𝓝[≠] τ) (𝓝 0) := by
    have hc' : Tendsto (fun t => ‖deriv (jacobi M f) t‖^2/2) (𝓝[≠] τ) (𝓝 (‖deriv (jacobi M f) τ‖^2/2)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    have h₀ : Tendsto (fun t => ‖deriv (jacobi M f) t‖^2/2-‖deriv (jacobi M f) τ‖^2/2)
        (𝓝[≠] τ) (𝓝 0) := by
      have hi := hc'.sub_const (‖deriv (jacobi M f) τ‖^2/2)
      rw [sub_self] at hi
      exact hi
    simpa only [p,mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0)] using!
      (h₀.sub ((nearby τ).const_mul l)).sub
        (((nearby τ).pow 2).const_mul (z/2))
  have hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p
      (⟪deriv (jacobi M f) t,Ejection.force M f t⟫-l-z*(t-τ)) t := by
    filter_upwards [hr] with t ht
    have hd := (hasDerivAt_id' t).sub_const τ
    convert! (((ht.sub_const (‖deriv (jacobi M f) τ‖^2/2)).sub (hd.const_mul l)).sub
      ((hd.pow 2).const_mul (z/2))) using 1
    ring
  have he := (j.arc.integrate_weight 2 hz hd j.external_power).add
    ((j.arc.clock_defect j.virial_jet).const_mul (z/2))
  convert! he.congr' _ using 2
  · norm_num; ring
  filter_upwards with t
  simp only [p,l,z]
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
