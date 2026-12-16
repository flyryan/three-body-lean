module

public import ThreeBody.SpaceFlyoutCoulombImpactAngularRead

/-! # Excluding the reflected energy branch without a mass list -/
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
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}


lemma contrast_open (M : Masses) (ha : -1 ≤ a ∧ a ≤ 2) :
    -1 < contrast M a ∧ contrast M a < 2 := by
  have hp := ratio_pos M
  rw [contrast,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

/-- Sufficient sign test from the magnitude and exterior field. The first
disjunct also allows the preceding spin test on an individual solution. -/
def Decisive (p : ℝ → ℝ) (τ η h ω ι : ℝ) : Prop :=
  ι+18*h*p τ/5 < 0 ∨ 18*η*ambient ω (p τ) ≤ 8*|h|^3/75

namespace Fingerprint
variable (j : Fingerprint p τ M e h ι a) (k : Fingerprint p τ N e' h₀ ε b)
include j k


omit k in
lemma multiplier_pos : 0 < 6*signature M*ambient (√(marker M)) (p τ) := by
  have hh := ambient_pos (Real.sqrt_pos.mpr (Inertia.marker_pos M)) j.fit.positive
  have ht := j.fit.sharp
  positivity

theorem resolve (hd : deriv p τ ≠ 0) (hn : 0 ≤ ε)
    (hs : Decisive p τ (signature M) h (√(marker M)) ι) :
    h₀=h ∧ e'=e ∧ ε=ι ∧ contrast M a=contrast N b := by
  apply (j.info k hd).resolve_right
  rintro ⟨_,_,ht,hc⟩
  rcases hs with hneg|hlarge
  · linarith only [hn,ht,hneg]
  have hm := congrArg abs hc
  rw [abs_mul,abs_of_pos j.multiplier_pos,abs_div,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0:ℝ)<8),abs_of_pos (by norm_num : (0:ℝ)<75)] at hm
  have hh : |contrast M a-contrast N b| < 3 := by
    obtain ⟨ha,hb⟩ := contrast_open M j.bounds
    obtain ⟨hx,hy⟩ := contrast_open N k.bounds
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  linarith only [mul_lt_mul_of_pos_left hh j.multiplier_pos,hlarge,hm]

theorem endpoint (hd : deriv p τ ≠ 0) (hm : M.m₂=M.m₃)
    (hs : (a=2 ∧ h≤0) ∨ (a= -1 ∧ 0≤h)) : h₀=h := by
  rcases j.info k hd with ⟨hh,_⟩|⟨hh,_,_,hc⟩
  · exact hh
  obtain ⟨hl,hu⟩ :=
    contrast_bounds hm (j.fit.magnitude k.fit).1 (j.marker_eq k hd) k.bounds
  by_cases hz : h=0
  · simp [hh,hz]
  rcases hs with ⟨rfl,ha⟩|⟨rfl,ha⟩
  · have ht := mul_nonneg j.multiplier_pos.le (sub_nonneg.mpr hu)
    have hx := pow_pos (neg_pos.mpr (lt_of_le_of_ne ha hz)) 3
    linarith only [ht,hx,hc]
  have ht := mul_nonpos_of_nonneg_of_nonpos j.multiplier_pos.le (sub_nonpos.mpr hl)
  have hx := pow_pos (lt_of_le_of_ne ha (Ne.symm hz)) 3
  linarith only [ht,hx,hc]

end Fingerprint

end Impact

end Tidal.LongRange

end ThreeBody.Space
