module

public import ThreeBody.SpaceFlyoutMomentsNarrow

/-! # An absolute remainder for the tidal coefficient at every instant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
lemma two_projections (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 23/1000000)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 1/10000000) (hn : ‖y‖ = 1) :
    |⟪x,y⟫ - 3/5*r| ≤ 24/1000000 ∧ |moment x y 2 - 4/5*r| ≤ 24/1000000 := by
  have hb := abs_real_inner_le_norm (x-r • base) y
  have hc := abs_real_inner_le_norm base (y-axis)
  have hm := (Slow.component _).trans (moment_le (x-r • base) y)
  have hs := (Slow.component _).trans (moment_le base (y-axis))
  rw [hn,mul_one,inner_sub_left,real_inner_smul_left] at hb
  rw [base_norm,one_mul,inner_sub_right,
    show ⟪base,axis⟫ = 3/5 by norm_num [base,axis,dot3]] at hc
  rw [hn,mul_one,show moment (x-r • base) y 2 = moment x y 2 - r*moment base y 2 by
    simp [moment];ring] at hm
  rw [base_norm,one_mul,show moment base (y-axis) 2 = moment base y 2 - 4/5 by
    norm_num [moment,base,axis]] at hs
  have h (v w q : ℝ) (hv : |v-r*w| ≤ ‖x-r • base‖) (hw : |w-q| ≤ ‖y-axis‖) :
      |v-q*r| ≤ 24/1000000 := by
    rw [show v-q*r = (v-r*w)+r*(w-q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    exact (add_le_add (hv.trans hx)
      (mul_le_mul hu (hw.trans hy) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  exact ⟨h _ _ _ hb hc,h _ _ _ hm hs⟩

lemma quadratic_error (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 23/1000000)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 1/10000000) (hn : ‖y‖ = 1) (hx' : ‖x‖ = r) :
    |orientation x y - 12/25*r^2| ≤ 46/1000000 := by
  obtain ⟨h₁,h₂⟩ := two_projections hr hx hu hy hn
  have hm := (Slow.component _).trans (moment_le x y)
  rw [hx',hn,mul_one] at hm
  rw [orientation,show ⟪x,y⟫*moment x y 2-12/25*r^2 =
    (⟪x,y⟫-3/5*r)*moment x y 2 + 3/5*r*(moment x y 2-4/5*r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 3/5*r by positivity)]
  exact (add_le_add (mul_le_mul h₁ (hm.trans hu) (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3/5)) h₂
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

lemma scaled_torque (g : Trial p k D f) (hk : |k| ≤ 1/100000) (ht : 0 ≤ t) :
    |drive (f t) * rho mass f t^3 - 36/25*lengthAt f t^2| ≤ 16/100000 := by
  have hr := extent g ht
  have hh := g.tail.apart ht
  have he := (model hh hr (g.short ht)).tidal
  have hd := quadratic_error (by exact norm_nonneg _) (close_base g hk ht) (g.short ht)
    (close_axis g ht) (face_norm (far g ht)) rfl
  change |drive (f t) * size (f t)^3 - 36/25*lengthAt f t^2| ≤ _
  rw [scaled hh (far g ht)]
  generalize factorQ (plus (f t)) (minus (f t)) = b at he ⊢
  change |orientation _ (face (Flyout.offset mass (f t))) - _| ≤ _ at hd
  generalize orientation (pair (f t)) (face (Flyout.offset mass (f t))) = w at hd ⊢
  have hb : |b| ≤ 301/100 := by
    rw [abs_le];constructor <;>linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [show w*b - 36/25*lengthAt f t^2 =
    (w-12/25*lengthAt f t^2)*b+12/25*lengthAt f t^2*(b-3) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 12/25*lengthAt f t^2 by positivity)]
  have hx : lengthAt f t ≤ 11/10 := g.short ht
  have hq := pow_le_pow_left₀ (show 0 ≤ lengthAt f t from norm_nonneg _) hx 2
  exact (add_le_add (mul_le_mul hd hb (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 12/25)) he
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

end Tidal.Shooting.Moments

end ThreeBody.Space
