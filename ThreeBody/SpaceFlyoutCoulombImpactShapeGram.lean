module

public import ThreeBody.SpaceFlyoutCoulombImpactEight

/-! # The exterior Gram matrix and the tidal strength at one measured collision -/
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
lemma Matches.physical (h : Matches (inertiaAt M f) s (inertiaAt N f') t)
    (j : Sight M e D f s d) (k : Sight N e' D' f' t w) :
    finite M e f s=finite N e' f' t ∧
      tidalCoeff (signature M) (internal M e f s) (tide M (jacobi M f s) d)=
      tidalCoeff (signature N) (internal N e' f' t) (tide N (jacobi N f' t) w) := by
  obtain ⟨z,hp,hq⟩ := h
  have he := j.refined.unique hp.2.2
  have hf := hq.2.2.unique k.refined
  exact ⟨he.2.1.trans hf.2.1,he.2.2.2.2.trans hf.2.2.2.2⟩

theorem Matches.fixed (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) :
    OuterGram (jacobi M f s) (deriv (jacobi M f) s)
      (jacobi M f' t) (deriv (jacobi M f') t) ∧
    internal M e f s=internal M e f' t ∧
    tide M (jacobi M f s) d=tide M (jacobi M f' t) w := by
  have hp := outer_pos M
  have hi := h.size
  have hD : dilationAt M f s=dilationAt M f' t := by rw [dilationAt,dilationAt,h.rate]
  rw [j.inertia,k.inertia] at hi
  rw [j.expansion,k.expansion] at hD
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_left_cancel₀ hp.ne' hi)
  have he := j.exterior_at.trans (by rw [k.exterior_at,hn] : _ = exterior M (f' t))
  obtain ⟨ha,hb⟩ := h.physical j k
  rw [finite,finite,exteriorDatum,exteriorDatum,he] at ha
  have hw : internal M e f s=internal M e f' t := by
    unfold internal
    linarith only [ha]
  refine ⟨⟨hn,?_,mul_left_cancel₀ hp.ne' hD⟩,hw,?_⟩
  · rw [internal,internal,Site.inner_energy,Site.inner_energy,he] at hw
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply mul_left_cancel₀ hp.ne'
    linarith only [hw]
  rw [tidalCoeff,tidalCoeff,hw] at hb
  exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<6) (sig_pos M)).ne'
    (sub_left_inj.mp hb)

theorem Eight.fixed (h : Eight (inertiaAt M f) s (inertiaAt M f') t)
    (j : Sight M e D f s d) (k : Sight M e D' f' t w) :
    octupole M (jacobi M f s) d=octupole M (jacobi M f' t) w := by
  obtain ⟨hg,hi,ht⟩ := h.seven.fixed j k
  have he := h.skew j k
  rw [imprintSkew,imprintSkew,hi,ht,hg.curvature_match j.radius_pos,skewCoeff,skewCoeff] at he
  apply mul_left_cancel₀ (binding_pos M).ne'
  exact mul_left_cancel₀ (mul_pos (by norm_num : (0:ℝ)<135/11) (sig_pos M)).ne'
    (add_left_cancel he)

end Impact

end Tidal.LongRange

end ThreeBody.Space
