module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfMass

/-! # The monopole part of the spectator power has an ordinary second-order expansion -/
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

lemma central_law (M : Masses) (hx : 0 < ‖X t‖) (hv : HasDerivAt X y t) :
    HasDerivAt (fun s => central M (X s)) (jerk M (X t) y) t := by
  have hh := gradient (x:=-X t) (ρ:=fun u => u-t) (Z:=fun u => -X u)
    (d:=y) (a:= -1) (by rw [norm_neg]; exact hx)
    (hv.neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (by rw [neg_one_smul];exact hv.neg.tendsto_slope)
  rw [neg_neg,one_smul] at hh
  have hd : HasDerivAt (fun s => pull (-X s)) (stretch (-X t) y) t :=
    hasDerivAt_iff_tendsto_slope.mpr hh
  exact hd.const_smul (Detection.gravity M)

lemma jerk_diff (M : Masses) (hx : 0 < ‖X t‖) (hu : DifferentiableAt ℝ X t)
    (hv : DifferentiableAt ℝ Y t) :
    DifferentiableAt ℝ (fun s => jerk M (X s) (Y s)) t := by
  have hn := (Burrau.radial_rate hx hu.hasDerivAt).differentiableAt
  simp only [jerk,stretch,norm_neg]
  have hh : DifferentiableAt ℝ (fun s => 3*⟪-X s,Y s⟫/‖X s‖^5) t :=
    ((hu.neg.inner ℝ hv).const_mul (3:ℝ)).div (hn.pow 5) (pow_ne_zero _ hx.ne')
  exact ((hh.smul hu.neg).sub (((hn.pow 3).inv (pow_ne_zero _ hx.ne')).smul hv)).const_smul (Detection.gravity M)

def farPower (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  ⟪deriv (jacobi M f) t,central M (jacobi M f t)⟫

def farRate (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  ⟪deriv (jacobi M f) t,jerk M (jacobi M f t) (deriv (jacobi M f) t)⟫+
    ⟪Ejection.force M f t,central M (jacobi M f t)⟫

lemma Site.far_law (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (farPower M f) (farRate M f t) t := by
  have hn := (Ejection.spectator_diff j.law j.separate).continuousAt.norm.eventually
    (lt_mem_nhds j.radius_pos)
  filter_upwards [j.vicinity,mem_nhdsWithin_of_mem_nhds hn] with t ht hu
  obtain ⟨ha,_,hb⟩ := (ordinary_edges _).mp ht.2.2.1
  have hp : 0 < separation (f t) := lt_min (norm_pos_iff.mpr ha)
      (norm_pos_iff.mpr (by rw [←neg_sub]; exact neg_ne_zero.mpr hb))
  exact (Ejection.spectator_law j.flight ht.1 hp).inner ℝ
    (central_law M hu (Ejection.spectator_diff ht.2.1 hp).hasDerivAt)

end Impact

end Tidal.LongRange

end ThreeBody.Space
