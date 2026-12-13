module

public import ThreeBody.SpaceSphereMap

/-! # The normalized vector field is real analytic at every point -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

attribute [local fun_prop] L_smooth Lt_smooth ContDiffAt.inner

lemma sphere_R (v : Sphere) : ContDiffAt ℝ ⊤ (fun t : Sphere => R t.1) v := by
  unfold R r₁ r₂ r₃
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma ell_all (v : Sphere) : ContDiffAt ℝ ⊤ ell v := by
  unfold ell R vol r₁ r₂ r₃
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_X₁ (M : Masses) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => X₁ M t.1) v := by
  unfold X₁ X D₁ r₂ r₃ b₂ b₃ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_Y₁ (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => hY₁ M e t.2.2 t.1) v := by
  unfold hY₁ Y hA₁ D₁ hd₂ hd₃ r₂ r₃ b₂ b₃ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_X₂ (M : Masses) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => X₂ M t.1) v := by
  unfold X₂ X D₂ r₃ r₁ b₃ b₁ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_Y₂ (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => hY₂ M e t.2.2 t.1) v := by
  unfold hY₂ Y hA₂ D₂ hd₃ hd₁ r₃ r₁ b₃ b₁ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_X₃ (M : Masses) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => X₃ M t.1) v := by
  unfold X₃ X D₃ r₁ r₂ b₁ b₂ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_Y₃ (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => hY₃ M e t.2.2 t.1) v := by
  unfold hY₃ Y hA₃ D₃ hd₁ hd₂ r₁ r₂ b₁ b₂ B
  simp only [← real_inner_self_eq_norm_sq]
  fun_prop

lemma sphere_numerator (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => numerator M e t.2.2 t.1) v := by
  have hx₁ := sphere_X₁ M v
  have hx₂ := sphere_X₂ M v
  have hx₃ := sphere_X₃ M v
  have hy₁ := sphere_Y₁ M e v
  have hy₂ := sphere_Y₂ M e v
  have hy₃ := sphere_Y₃ M e v
  unfold numerator db B
  fun_prop

lemma sphere_poly (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ ⊤ (fun t : Sphere => poly M e t.2.2 t.1) v := by
  have hx₁ := sphere_X₁ M v
  have hx₂ := sphere_X₂ M v
  have hx₃ := sphere_X₃ M v
  have hy₁ := sphere_Y₁ M e v
  have hy₂ := sphere_Y₂ M e v
  have hy₃ := sphere_Y₃ M e v
  have h := sphere_numerator M e v
  have hr := sphere_R v
  unfold poly
  fun_prop

lemma sphere_n (M : Masses) (e : ℝ) (v : Sphere) : ContDiffAt ℝ ⊤ (n M e) v :=
  contDiffAt_snd.snd.smul (sphere_poly M e v)

lemma sphere_chi (M : Masses) (e : ℝ) (v : Sphere) : ContDiffAt ℝ ⊤ (chi M e) v := by
  have hn := sphere_n M e v
  have hl := ell_all v
  unfold chi dot
  fun_prop

theorem sphere_analytic (M : Masses) (e : ℝ) (v : Sphere) :
    AnalyticAt ℝ (sphereField M e) v := by
  have hn := sphere_n M e v
  have hl := ell_all v
  have hc := sphere_chi M e v
  apply ContDiffAt.analyticAt
  unfold sphereField
  fun_prop

theorem sphere_smooth (M : Masses) (e : ℝ) (v : Sphere) :
    ContDiffAt ℝ 1 (sphereField M e) v :=
  (sphere_analytic M e v).contDiffAt

end ThreeBody.Space
