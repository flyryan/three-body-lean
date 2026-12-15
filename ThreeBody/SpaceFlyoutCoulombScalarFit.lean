module

public import ThreeBody.SpaceFlyoutCoulombDecode

/-! # Exact identification when a delayed stream does not settle -/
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
lemma Model.level (j : Model h p a k e q) (hh : 0 < h) (hc : Calm q) :
    Level h p := by
  have step₀ (w : ℝ) (hw : 0 < w)
      (hlim : Tendsto (bend w (fun t => p t-q t)) atTop (𝓝 (2*a*w^2))) :
      ∃ u, Tendsto (bend w p) atTop (𝓝 u) := by
    rw [sub_bend] at hlim
    refine ⟨_,(hlim.add (hc.midpoint hw)).congr fun t => ?_⟩
    simp only [bend,sub_add_cancel]
  exact ⟨step₀ h hh j.first,step₀ _ (by positivity) j.second⟩

lemma Model.steady_iff (j : Model h p a k e q) (hh : 0 < h) :
    Level h p ↔ Constant (4*e-2*a) k q :=
  ⟨j.resting hh,fun hq => j.level hh (calm_limit hq.2)⟩

lemma Apart.steady_iff (j : Apart M e D f W) (hh : 0 < h) :
    Level h (inertiaAt M f) ↔ Round M e f W := by
  refine ⟨fun hp => round_read ((j.model hh).resting hh hp),fun hr => ?_⟩
  exact (j.model hh).level hh (calm_limit ((hr.2.pow 2).const_mul (innerMass M)))

lemma difference (h₁ : Tendsto (bend h (fun t => p t-q t)) atTop (𝓝 (2*a*h^2)))
    (h₂ : Tendsto (bend h (fun t => p t-z₁ t)) atTop (𝓝 (2*b*h^2)))
    (hf : Finite (fun t => q t-z₁ t)) :
    2*b*h^2-2*a*h^2 = 0 ∧ Lost h (fun t => q t-z₁ t) := by
  rw [sub_bend] at h₁ h₂
  apply hf.affine
  rw [sub_bend]
  exact (h₂.sub h₁).congr fun _ => by ring

/-- Identifiability entirely within the scalar model. No orbital data or
uncertainty rates are needed. The inner size is identified modulo vanishing error. -/
theorem Model.unique {e' : ℝ} (j : Model h p a k₁ e q) (o : Model h p b k₂ e' z₁)
    (hh : 0 < h) (hv : ¬ Level h p) :
    a = b ∧ k₁ = k₂ ∧ e = e' ∧ Tendsto (fun t => q t-z₁ t) atTop (𝓝 0) := by
  have hf := j.signal.bounded.sub o.signal.bounded
  obtain ⟨he,hg⟩ := difference j.first o.first hf
  have h₂ := (difference j.second o.second hf).2
  have heq : a=b := by
    have h' : (a-b)*(2*h^2) = 0 := by linarith only [he]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right (by positivity))
  subst b
  have hc := calm_pair (Tame.sub j.signal.tame o.signal.tame) hh hg h₂
  rcases inverse j.signal o.signal hc with ⟨hk,hd,ht⟩|hr
  · exact ⟨rfl,hk,by linarith only [hd],ht⟩
  exact (hv ((j.steady_iff hh).mpr hr.1)).elim

/-- Vanishing perturbations in the two observed streams preserve every model. -/
theorem Agree.model (h₀ : Agree h p p₁) (j : Model h p₁ a k e q) :
    Model h p a k e q := by
  have transfer (w b : ℝ) (ht : Blur w (fun t => p t-p₁ t))
      (hl : Tendsto (bend w (fun t => p₁ t-q t)) atTop (𝓝 b)) :
      Tendsto (bend w (fun t => p t-q t)) atTop (𝓝 b) := by
    rw [Blur,sub_bend] at ht
    rw [sub_bend] at hl ⊢
    have he := ht.add hl
    rw [zero_add] at he
    exact he.congr fun _ => by ring
  exact ⟨transfer _ _ h₀.1 j.first, transfer _ _ h₀.2 j.second,j.signal⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
