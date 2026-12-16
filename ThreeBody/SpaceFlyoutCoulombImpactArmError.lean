module

public import ThreeBody.SpaceFlyoutCoulombImpactArmLimit

/-! # Control of the divided remainders up to the binary -/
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

def error0 (M : Masses) (f : ℝ → Triple3) (t k : ℝ) := defect0 (reach M f t)
  (lengthAt f t) (aim M f t) (armLength M f t k) k
def error1 (M : Masses) (f : ℝ → Triple3) (t k : ℝ) := defect1 (reach M f t)
  (lengthAt f t) (aim M f t) (armLength M f t k) k
def error2 (M : Masses) (f : ℝ → Triple3) (t k : ℝ) := defect2 (reach M f t)
  (lengthAt f t) (aim M f t) (armLength M f t k) k (along M f t) (swell M f t)

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma r0_bound (k : ℝ) : ∃ a, Tendsto
    (fun t => r0 (aim M f t) (reach M f t^2) (roll M f k t) (rel M f k t))
      (𝓝[≠] τ) (𝓝 a) := by
  have hg : Continuous (fun q : ℝ × ℝ × ℝ => sqDefect q.1 q.2.1 q.2.2) := by
    unfold sqDefect L2 L3 L4 L5
    fun_prop
  have hh := (j.polynomial_limit k sqDefect hg).neg
  exact ⟨_,hh.div ((j.scaled k).1.mul (j.denominator k)) (by norm_num)⟩

lemma r1_bound (k : ℝ) : ∃ a, Tendsto
    (fun t => r1 (aim M f t) (reach M f t^2) (roll M f k t) (rel M f k t))
      (𝓝[≠] τ) (𝓝 a) := by
  obtain ⟨_,h⟩ := j.r0_bound k
  obtain ⟨ha,hb⟩ := j.scaled k
  have hg := j.polynomial_limit k shiftDefect (by unfold shiftDefect L4 L5; fun_prop)
  have hp := (j.aim_limit.mul hb).sub ((j.reach_limit.pow 2).mul (hb.pow 2))
  exact ⟨_,((hp.mul h).add hg).div (ha.pow 2) (by norm_num)⟩

lemma r2_bound (k : ℝ) : ∃ a, Tendsto
    (fun t => r2 (aim M f t) (reach M f t^2) (roll M f k t) (rel M f k t)
      (along M f t) (swell M f t)) (𝓝[≠] τ) (𝓝 a) := by
  obtain ⟨_,h⟩ := j.r0_bound k
  obtain ⟨ha,hb⟩ := j.scaled k
  have hg : Continuous (fun q : ℝ × ℝ × ℝ × ℝ × ℝ =>
      powerDefect q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
    unfold powerDefect V2 V3 L2 L3 L4 L5
    fun_prop
  have hq := (hg.tendsto _).comp (j.aim_limit.prodMk_nhds
    ((j.reach_limit.pow 2).prodMk_nhds
      (hb.prodMk_nhds (j.along_limit.prodMk_nhds j.swell_limit))))
  have hp := ((((j.reach_limit.pow 2).mul hb).mul j.along_limit).sub j.swell_limit).mul (hb.pow 2)
  exact ⟨_,((hp.mul h).add hq).div (ha.pow 2) (by norm_num)⟩

lemma arm_remainders (k : ℝ) :
    (∃ a, Tendsto (fun t => error0 M f t k) (𝓝[≠] τ) (𝓝 a)) ∧
    (∃ a, Tendsto (fun t => error1 M f t k) (𝓝[≠] τ) (𝓝 a)) ∧
    (∃ a, Tendsto (fun t => error2 M f t k) (𝓝[≠] τ) (𝓝 a)) := by
  obtain ⟨_,h₀⟩ := j.r0_bound k
  obtain ⟨_,h₁⟩ := j.r1_bound k
  obtain ⟨_,h₂⟩ := j.r2_bound k
  have hr := j.reach_limit
  have hp := j.radius_pos
  have hh := (tendsto_const_nhds (x:=k)).div (hr.pow 2) (pow_pos hp 2).ne'
  exact ⟨⟨_,((hh.pow 6).mul h₀).div hr hp.ne'⟩,
    ⟨_,((hh.pow 6).mul h₁).div hr hp.ne'⟩,
    ⟨_,((hh.pow 4).mul h₂).div (hr.pow 3) (pow_pos hp _).ne'⟩⟩

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
