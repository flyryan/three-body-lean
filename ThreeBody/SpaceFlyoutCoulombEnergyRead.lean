module

public import ThreeBody.SpaceFlyoutCoulombTwoChannels

/-! # Two-delay inverse theorem for escaping binary pairs -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

/-- Constant limiting inner size, including the numerical value fixed by the energy. -/
def Round (M : Masses) (e : ℝ) (f : ℝ → Triple3) (W : E) :=
  2*e < leading M W ∧
    Tendsto (lengthAt f) atTop (𝓝 (binding M / (leading M W-2*e)))

lemma round_read (hr : Constant (cost M e W) (coefficient M) (inside M f)) :
    Round M e f W := by
  obtain ⟨hc,hp⟩ := hr
  have hb : 2*e < leading M W := by unfold cost at hc; linarith
  refine ⟨hb,?_⟩
  have ha := (inner_pos M)
  have hl := hp.sqrt.div_const (√(innerMass M))
  have hk : coefficient M / cost M e W < 0 :=
    div_neg_of_pos_of_neg (coefficient_pos M) hc
  rw [Real.sqrt_sq_eq_abs,abs_of_neg hk,
    show -(coefficient M/cost M e W) / √(innerMass M) =
    binding M/(leading M W-2*e) by
      have hn := (Real.sqrt_pos.mpr ha).ne'
      have hd := (sub_pos.mpr hb).ne'
      rw [coefficient,show cost M e W = -2*(leading M W-2*e) by unfold cost; ring]
      field_simp] at hl
  exact hl.congr fun t => by rw [inside_root,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ha).ne']

lemma round_has_limit (hr : Round M e f W) :
    ∃ r > 0, Tendsto (lengthAt f) atTop (𝓝 r) :=
  ⟨_,div_pos (binding_pos M) (sub_pos.mpr hr.1),hr.2⟩

namespace Apart
variable (j : Apart M e D f W) (o : Apart N e' D' f' W')
include j o

/-- The inner force coefficient and the total energy are recovered even across
different masses, unless both separations tend to positive constants. -/
theorem alternatives (hh : 0 < h) (hs : Agree h (inertiaAt M f) (inertiaAt N f')) :
    leading M W = leading N W' ∧
    ((coefficient M = coefficient N ∧ e = e' ∧
       Tendsto (fun t => inside M f t-inside N f' t) atTop (𝓝 0)) ∨
     (Round M e f W ∧ Round N e' f' W')) := by
  obtain ⟨he,hc⟩ := j.split_lags o hh hs
  refine ⟨he,?_⟩
  rcases inverse j.pulse o.pulse hc with ⟨hk,hb,ht⟩|⟨ha,hb⟩
  · unfold cost at hb
    exact Or.inl ⟨hk,by linarith only [hb,he],ht⟩
  · exact Or.inr ⟨round_read ha,round_read hb⟩

theorem read (hh : 0 < h) (hs : Agree h (inertiaAt M f) (inertiaAt N f'))
    (hn : ¬ ∃ r > 0, Tendsto (lengthAt f) atTop (𝓝 r)) :
    leading M W = leading N W' ∧ coefficient M = coefficient N ∧ e = e' ∧
      Tendsto (fun t => inside M f t-inside N f' t) atTop (𝓝 0) := by
  obtain ⟨he,hr⟩ := j.alternatives o hh hs
  exact ⟨he,hr.resolve_right fun hc => hn (round_has_limit hc.1)⟩

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
