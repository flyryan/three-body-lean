module

public import ThreeBody.SpaceAnalyticDisk

/-! # Real and complex uniqueness by the same contraction -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : F → F} {A r : ℝ}

lemma DiscBound.unique {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F]
    {s : Set 𝕜} {c : 𝕜} {g k : 𝕜 → F} (h : DiscBound G A r)
    (hs : Convex ℝ s) (hc : c ∈ s) (hsub : s ⊆ ball c r) (hval : g c = k c)
    (bg : ∀ z ∈ s, ‖g z‖ ≤ 2) (bk : ∀ z ∈ s, ‖k z‖ ≤ 2)
    (dg : ∀ z ∈ s, HasDerivAt g (G (g z)) z)
    (dk : ∀ z ∈ s, HasDerivAt k (G (k z)) z) : EqOn g k s := by
  have hi (m : ℕ) : ∀ z ∈ s, ‖g z - k z‖ ≤ 4 * (1/2:ℝ)^m := by
    induction m with
    | zero =>
      intro z hz
      rw [pow_zero, mul_one]
      linarith [norm_sub_le (g z) (k z), bg z hz, bk z hz]
    | succ m ih =>
      intro z hz
      have hm := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w hw => ((dg w hw).sub (dk w hw)).hasDerivWithinAt)
        (fun w hw => (h.lip _ _ (bg w hw) (bk w hw)).trans
          (mul_le_mul_of_nonneg_left (ih w hw) (zero_le_one.trans h.large))) hc hz
      simp only [Pi.sub_apply, hval, sub_self, sub_zero] at hm
      have hz' : ‖z - c‖ ≤ r :=
        (show ‖z - c‖ < r by simpa [mem_ball, dist_eq_norm] using hsub hz).le
      rw [pow_succ, ← mul_assoc]
      exact hm.trans (h.contraction (by positivity) hz')
  intro z hz
  have hl : Tendsto (fun m : ℕ => 4 * (1/2:ℝ)^m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
      (by norm_num) (by norm_num)).const_mul 4
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto' hl (fun m => hi m z hz)))

lemma cast_mem_disk {t a : ℝ} (ht : t ∈ ball a r) : (t : ℂ) ∈ ball (a : ℂ) r := by
  simpa only [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using ht

lemma real_foot {z : ℂ} {a : ℝ} (hz : z ∈ ball (a : ℂ) r) : z.re ∈ ball a r := by
  rw [mem_ball, dist_eq_norm] at hz ⊢
  simpa only [Complex.sub_re, Complex.ofReal_re, Real.norm_eq_abs] using
    (Complex.abs_re_le_norm (z - a)).trans_lt hz

lemma vertical_disk (z : ℂ) : z ∈ ball (z.re : ℂ) r ↔ |z.im| < r := by
  have he : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I :=
    sub_eq_iff_eq_add'.mpr (Complex.re_add_im z).symm
  rw [mem_ball, dist_eq_norm, he, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs]

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

lemma DiscBound.real_eq {a : ℝ} {g : ℂ → F} {v : ℝ → F} (h : DiscBound G A r)
    (hg : g a = v a) (bg : ∀ z ∈ ball (a : ℂ) r, ‖g z‖ ≤ 2)
    (dg : ∀ z ∈ ball (a : ℂ) r, HasDerivAt g (G (g z)) z)
    (dv : ∀ t : ℝ, HasDerivAt v (G (v t)) t) (bv : ∀ t : ℝ, ‖v t‖ ≤ 1) :
    ∀ t ∈ ball a r, g (t : ℂ) = v t := by
  have hu : EqOn (fun t : ℝ => g t) v (ball a r) := by
    refine h.unique (convex_ball _ _) (mem_ball_self h.pos) (Subset.rfl) hg
      (fun t ht => bg _ (cast_mem_disk ht)) (fun t _ => (bv t).trans (by norm_num))
      ?_ (fun t _ => dv t)
    intro t ht
    have ht' : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
      have h₀ := Complex.ofRealCLM.hasDerivAt (x := t)
      rw [show Complex.ofRealCLM 1 = 1 by simp] at h₀
      exact h₀
    simpa only [Function.comp_def, one_smul] using
      (dg _ (cast_mem_disk ht)).scomp t ht'
  exact fun _ ht => hu ht

end ThreeBody.Space
