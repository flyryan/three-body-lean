module

public import ThreeBody.SpatialMesh

/-! # Clock readings that stay separated despite rounding -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

def stepSpan (M : Masses) (e b h : ℝ) :=
  min (width M e / 2 * h) (Meter.radius M e (b/2))

def clockGap (M : Masses) (e b h : ℝ) :=
  Meter.gain M (b/2) * stepSpan M e b h ^ 3

lemma stepSpan_pos (M : Masses) (e : ℝ) (hb : 0 < b) (hh : 0 < h) :
    0 < stepSpan M e b h :=
  lt_min (mul_pos (div_pos (width_pos M e) two_pos) hh) (Meter.radius_pos M e (by positivity))

lemma gap_pos (M : Masses) (e : ℝ) (hb : 0 < b) (hh : 0 < h) : 0 < clockGap M e b h :=
  mul_pos (Meter.gain_pos M (by positivity)) (pow_pos (stepSpan_pos M e hb hh) _)

lemma clock_separation (H : Run M e z) (hb : 0 < b) (hh : 0 < h)
    (hs : b ≤ barrier (refocus M e z s u)) (ht : stamp (refocus M e z s u) = T)
    (hl : (l:ℝ)+h ≤ u) (hr : u+h ≤ (r':ℝ)) (hi : edgeBound l r' ≤ 1/2) :
    clockGap M e b h ≤ T - stamp (refocus M e z s l) ∧
    clockGap M e b h ≤ stamp (refocus M e z s r') - T := by
  have hd := width_pos M e
  have hl' := (abs_le.mp ((edge_left _ _).trans hi)).1
  have hr' := (abs_le.mp ((edge_right _ _).trans hi)).2
  have hl₁ := expanded_growth hd hl' (by linarith : (l:ℝ) ≤ u) (by linarith)
  have hr₁ := expanded_growth hd (by linarith : -(1/2) ≤ u) (by linarith) hr'
  have hl₂ : stepSpan M e b h ≤ expanded (width M e) u - expanded (width M e) l :=
    (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left
      (by linarith only [hl] : h ≤ u-l) (by positivity)).trans hl₁)
  have hr₂ : stepSpan M e b h ≤ expanded (width M e) r' - expanded (width M e) u :=
    (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left
      (by linarith only [hr] : h ≤ (r':ℝ)-u) (by positivity)).trans hr₁)
  unfold refocus at hs ht ⊢
  obtain ⟨hg,hg'⟩ := Meter.two_sided H hb hs (stepSpan_pos M e hb hh) (min_le_right _ _)
  rw [ht] at hg hg'
  exact ⟨hg'.trans (sub_le_sub le_rfl (H.globe_strict.monotone (by linarith only [hl₂]))),
    hg.trans (sub_le_sub (H.globe_strict.monotone (by linarith only [hr₂])) le_rfl)⟩

lemma residual_eq (T : ℝ) (hh : 0 < A.2.2) :
    timeResidual T A = A.2.2 * (stamp A - T) := by
  rw [timeResidual,stamp,mul_sub,←mul_assoc,mul_inv_cancel₀ hh.ne',one_mul,mul_comm T]

end Horizon

end ThreeBody.Space
