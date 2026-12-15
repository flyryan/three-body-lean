module

public import ThreeBody.SpaceFlyoutCoulombSway

/-! # Three bounded primitives in physical time -/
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
open RadialPhase (mean mean_rate anomaly anomaly_mean mean_anomaly profile profile_cont)
variable {ν : ℝ}

def Cancels (X : ℝ → E) := ∃ Z, Bdd Z ∧ ∀ t, HasDerivAt Z (X t) t

lemma Cancels.add (hx : Cancels X) (hy : Cancels Y) :
    Cancels (fun t => X t+Y t) := by
  obtain ⟨F,⟨b,hb⟩,hf⟩ := hx
  obtain ⟨G,⟨c,hc⟩,hg⟩ := hy
  exact ⟨fun t => F t+G t,⟨b+c,fun t => (norm_add_le _ _).trans
    (add_le_add (hb t) (hc t))⟩,fun t => (hf t).add (hg t)⟩

lemma cancels_scalar {F : ℝ → ℝ} (hf : Continuous F)
    (hb : ∃ b, ∀ x, |Average.primitive F x| ≤ b) (hν : 0 < ν)
    (a θ : ℝ) (x : E) :
    Cancels (fun t => (a * F (ν*t+θ)) • x) := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨fun t => (a/ν * Average.primitive F (ν*t+θ)) • x, ⟨|a/ν| * b * ‖x‖,?_⟩,?_⟩
  · intro t
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _))
      (norm_nonneg _)
  intro t
  have h := ((Average.slope hf (ν*t+θ)).comp t
    (((hasDerivAt_id' t).const_mul ν).add_const θ)).const_mul (a/ν)
  have hr : HasDerivAt (fun s : ℝ => a/ν * Average.primitive F (ν*s+θ))
      (a * F (ν*t+θ)) t := by
    convert! h using 1
    field_simp
  exact hr.smul_const x

lemma corrections (hν : 0 < ν) (a b θ : ℝ) (x y w : E) :
    Cancels (fun t => (a^2 * Average.centered (ν*t+θ)) • x +
      (b*a^3 * cube (ν*t+θ)) • y + (3 * Average.oscillation a ν θ t) • w) := by
  have h₁ := cancels_scalar Average.centered_cont ⟨4,Average.square_bound⟩ hν (a^2) θ x
  have h₂ := cancels_scalar cube_cont cube_bound hν (b*a^3) θ y
  have h₃ := cancels_scalar wave_cont wave_bound hν (3*(a^2/ν)) θ w
  simpa only [Average.oscillation,mul_assoc] using (h₁.add h₂).add h₃

end Tidal.LongRange

end ThreeBody.Space
