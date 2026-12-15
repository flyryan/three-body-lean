module

public import ThreeBody.SpaceFlyoutKickBounds

/-! # Continuous square roots along a nonvanishing complex motion -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
lemma conj_rate {F : ℝ → ℂ} (H : HasDerivAt F z t) :
    HasDerivAt (fun t => conj (F t)) (conj z) t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t H

lemma real_rate {F : ℝ → ℂ} (H : HasDerivAt F z t) :
    HasDerivAt (fun t => (F t).re) z.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H

lemma imag_rate {F : ℝ → ℂ} (H : HasDerivAt F z t) :
    HasDerivAt (fun t => (F t).im) z.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H

theorem root_exists {F G : ℝ → ℂ}
    (hr : ∀ s ≥ 0, F s ≠ 0) (hd : ∀ s ≥ 0, HasDerivAt F (G s) s)
    (hc : ∀ s ≥ 0, ContinuousAt G s) (h₀ : z^2 = F 0) :
    ∃ q : ℝ → ℂ, q 0 = z ∧ ∀ s ≥ 0, q s ^ 2 = F s ∧
      HasDerivAt q (G s/(2*F s)*q s) s := by
  let b := fun s => G s/(2*F s)
  let c := fun s => b (max 0 s)
  have hb (s : ℝ) (hs : 0 ≤ s) : ContinuousAt b s :=
    (hc s hs).div (continuousAt_const.mul (hd s hs).continuousAt)
      (mul_ne_zero (by norm_num) (hr s hs))
  have he : Continuous c := continuous_iff_continuousAt.mpr fun s =>
    (hb (max 0 s) (le_max_left _ _)).comp (g:=b) (f:=fun x => max 0 x) (continuousAt_const.max continuousAt_id)
  let W := fun s : ℝ => ∫ t in (0:ℝ)..s, c t
  have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivAt W (b s) s := by
    have ha := intervalIntegral.integral_hasDerivAt_right
      (he.intervalIntegrable 0 s) (he.stronglyMeasurableAtFilter _ _) he.continuousAt
    rw [show c s = b s by dsimp [c];rw [max_eq_right hs]] at ha
    exact ha
  let L := fun s => F s * Complex.exp (-(2*W s))
  have hl (s : ℝ) (hs : 0 ≤ s) : HasDerivAt L 0 s := by
    have hp := hr s hs
    convert! (hd s hs).mul (((hw s hs).const_mul 2).neg.cexp) using 1
    dsimp only [b]
    field_simp
    ring
  have ha : W 0 = 0 := by simp [W]
  refine ⟨fun s => z * Complex.exp (W s),by simp only [ha,Complex.exp_zero,mul_one],?_⟩
  intro s hs
  constructor
  · have hi : ‖L s - L 0‖ ≤ (0:ℝ)-0 := displacement (g₀:=fun _ => 0) hs fun t ht =>
      ⟨_,_,hl t ht.1,hasDerivAt_const _ _,by simp⟩
    rw [sub_zero] at hi
    have hh := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hi (norm_nonneg _)))
    unfold L at hh
    rw [ha,mul_zero,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,←div_eq_mul_inv] at hh
    rw [mul_pow,h₀,←Complex.exp_nat_mul,Nat.cast_ofNat]
    exact ((div_eq_iff (Complex.exp_ne_zero _)).mp hh).symm
  convert! (hw s hs).cexp.const_mul z using 1
  unfold b
  ring

end Tidal.Shooting.Wave

end ThreeBody.Space
