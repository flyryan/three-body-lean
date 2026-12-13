module

public import ThreeBody.SpatialInterval
public import ThreeBody.SpaceDiscSeries

/-! # Passing from a strip solution to one disk series with prescribed coefficients -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {v w₁ : ℝ → Sphere} {u b d : ℝ} {B A : Sphere}

open Metric
variable {δ : ℝ}
  {C : Sphere [×8]→L[ℝ] Sphere} {D : Sphere [×10]→L[ℝ] Sphere}
  {V F : ℂ → ComplexState} {a : ℕ → Sphere}

lemma pullback (hd : 0 < δ)
    (h : ∀ ζ : ℂ, |ζ.im| < δ → HasDerivAt V (complexField C D (V ζ)) ζ)
    (ξ : ℂ) (hξ : ‖ξ‖ < 1) :
    HasDerivAt (V ∘ toStrip δ) (((δ:ℂ)/(1-ξ^2)) • complexField C D ((V ∘ toStrip δ) ξ)) ξ :=
  (h _ (toStrip_in hd hξ)).scomp ξ (toStrip_deriv δ hξ)

lemma pullback_real (δ : ℝ) (h : ∀ s : ℝ, V s = encode (v s)) (hu : |u| < 1) :
    (V ∘ toStrip δ) u = encode (v (expanded δ u)) := by
  rw [Function.comp_apply,toStrip_real _ hu,h]

lemma sum_decode (h : ∀ n, encode (a n) = discCoeff F n)
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hu : |u| < 1) (hx : F u = encode B) :
    HasSum (fun n => u^n • a n) B := by
  have hs := discCoeff_sum hf (z := (u:ℂ)) (by rwa [Complex.norm_real,Real.norm_eq_abs])
  have hd := hs.mapL decode
  have he (m : ℕ) : decode ((u:ℂ)^m • discCoeff F m) = u^m • a m := by
    rw [←h,←Complex.ofReal_pow,Complex.coe_smul,map_smul,decode_encode]
  simpa only [Function.comp_def,hx,he,decode_encode] using hd

lemma bound_decode (h : ∀ n, encode (a n) = discCoeff F n)
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hb : ∀ ξ : ℂ, ‖ξ‖ < 1 → ‖F ξ‖ ≤ 33/32)
    (m : ℕ) : ‖a m‖ ≤ 3 := by
  have hu := (decode_norm (discCoeff F m)).trans
    (mul_le_mul_of_nonneg_left (discCoeff_bound hf hb m) (by norm_num : (0:ℝ) ≤ 2))
  rw [←h,decode_encode] at hu
  exact hu.trans (by norm_num)

def coeffs (M : Masses) (e : ℝ) (x : Sphere) : ℕ → Sphere :=
  seriesTerm M e (width M e) x

theorem full_disk (M : Masses) (e : ℝ) (v : ℝ → Sphere)
    (hd : ∀ t, HasDerivAt v (sphereField M e (v t)) t) (hb : ∀ t, ‖v t‖ ≤ 1) :
    ∃ F : ℂ → ComplexState, DifferentiableOn ℂ F (ball 0 1) ∧
      (∀ ξ : ℂ, ‖ξ‖ < 1 → ‖F ξ‖ ≤ 33/32) ∧
      (∀ n, encode (coeffs M e (v 0) n) = discCoeff F n) ∧
      ∀ u : ℝ, |u| < 1 → F u = encode (v (expanded (width M e) u)) := by
  obtain ⟨C,D,_,_,hr,h⟩ := sphere_explicit_forms M e
  obtain ⟨V,hV,he,hb'⟩ := h v hd hb
  have hp := pullback (width_pos M e) hV
  have hx : (V ∘ toStrip (width M e)) 0 = encode (v 0) := by
    simpa only [Function.comp_apply,toStrip_zero,Complex.ofReal_zero] using he (0:ℝ)
  exact ⟨_,disk_differentiable hp,fun _ hz => hb' _ (toStrip_in (width_pos M e) hz),
    seriesTerm_discCoeff hr hx hp,fun _ hu => pullback_real _ he hu⟩

end ThreeBody.Space
