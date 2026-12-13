module

public import ThreeBody.SpaceCertPosition

/-! # Soundness of a finite position certificate in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma unscale_error {p q : Phase} {a b d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ 2*a) (hb2 : b ≤ 2) (hd : |a-b| ≤ d)
    (hp : ‖p‖ ≤ 1) (hv : ‖p-q‖ ≤ d) :
    ‖a⁻¹ • p - b⁻¹ • q‖ ≤ 4*d/b^2 := by
  have he : b^2 • (a⁻¹ • p - b⁻¹ • q) =
      (b/a*(b-a)) • p + b • (p-q) := by
    match_scalars <;> field_simp
    ring
  rw [le_div_iff₀ (by positivity),mul_comm,← abs_of_pos (sq_pos_of_pos hb),
    ← Real.norm_eq_abs,← norm_smul,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_pos (div_pos hb ha),abs_sub_comm,abs_of_pos hb]
  have h1 := mul_le_mul ((div_le_iff₀ ha).mpr hba) hd (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul h1 hp (norm_nonneg _) ((by
    have h := (abs_nonneg _).trans hd
    positivity) : 0 ≤ 2*d)
  have h3 := mul_le_mul hb2 hv (norm_nonneg _) (by norm_num)
  linarith only [h2,h3]

lemma projected_error (M : Masses) {z w : Sphere} {d : ℝ}
    (hz : ‖z‖ ≤ 1) (hd : ‖z-w‖ ≤ d) (hd1 : d < 1) (hm : 2*d < w.2.2) :
    ‖projected M z - projected M w‖ ≤ 32*d / w.2.2^3 := by
  have hd0 := (norm_nonneg _).trans hd
  have hdiff := (sphere_height_sub _ _).trans hd
  have hb : 0 < w.2.2 := by linarith
  have ha : 0 < z.2.2 := by linarith [(abs_le.mp hdiff).1]
  have hba : w.2.2 ≤ 2*z.2.2 := by linarith [(abs_le.mp hdiff).1]
  have hw : ‖w‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add w z
    rw [norm_sub_rev] at ht
    linarith
  have hb2 : w.2.2 ≤ 2 :=
    (le_abs_self _).trans (by
      rw [← Real.norm_eq_abs]
      exact (norm_snd_le w.2).trans ((norm_snd_le w).trans hw))
  have hp := (norm_fst_le z).trans hz
  have hv : ‖z.1-w.1‖ ≤ d := (norm_fst_le (z-w)).trans hd
  have h1 : ‖z.2.2⁻¹ • z.1‖ ≤ 2/w.2.2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      inv_mul_le_iff₀ ha,← mul_div_assoc,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right hp hb.le,hba]
  have h2 : ‖w.2.2⁻¹ • w.1‖ ≤ 2/w.2.2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((norm_fst_le w).trans hw) hb.le
  refine (pos_difference M h1 h2 (unscale_error ha hb hba hb2 hdiff hp hv)).trans ?_
  exact le_of_eq (by ring)

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

theorem Certificate.sound (H : Certificate a T ε l r N) (D : DiskData v a)
    (M : Masses) (hu : |u| < 1) (ht : stamp (v u) = T) :
    ‖projected M (v u) - finiteEstimate M a l r N‖ < ε := by
  have h := H.midpoint D hu ht
  have hp : 0 < (midState a l r N).2.2 := by
    linarith only [(norm_nonneg _).trans h,H.height]
  exact (projected_error M (D.bounded u hu) h H.small H.height).trans_lt
    ((div_lt_iff₀ (by positivity)).mpr H.precise)

end ThreeBody.Space
