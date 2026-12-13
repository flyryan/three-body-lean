module

public import ThreeBody.SpaceComplexDisk
public import ThreeBody.SpaceComplexJoin

/-! # One computable strip for all bounded spatial solutions at fixed masses and energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

/-- The field is given by the complexification of real multilinear forms of
degrees eight and ten. The strip and the output bound do not depend on
the solution. The real-time argument here is the sphere parameter. -/
theorem sphere_explicit_forms (M : Masses) (e : ℝ) :
    ∃ (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere),
      ‖A‖ ≤ 12 * fieldWeight M e ∧ ‖B‖ ≤ 39 * fieldWeight M e ∧
      (∀ v : Sphere, complexField A B (encode v) = encode (sphereField M e v)) ∧
      ∀ v : ℝ → Sphere, (∀ t, HasDerivAt v (sphereField M e (v t)) t) →
        (∀ t, ‖v t‖ ≤ 1) → ∃ V : ℂ → ComplexState,
          (∀ w : ℂ, |w.im| < width M e → HasDerivAt V (complexField A B (V w)) w) ∧
          (∀ t : ℝ, V (t : ℂ) = encode (v t)) ∧
          ∀ w : ℂ, |w.im| < width M e → ‖V w‖ ≤ 33/32 := by
  obtain ⟨A,B,ha,hb,hr⟩ := sphere_budgets M e
  obtain ⟨L,r,h⟩ := disc_bound (complexField_smooth A B)
  have he := complexField_real hr
  refine ⟨A,B,ha,hb,he,?_⟩
  intro v dv bv
  refine h.join (width_pos M e) (by norm_num : (33:ℝ)/32 ≤ 2)
    (v := fun t => encode (v t)) ?_ (fun t => (encode_norm _).trans (bv t))
    (fun t => complexField_disk ha hb t (bv t))
  intro t
  rw [he]
  exact encode.hasFDerivAt.comp_hasDerivAt t (dv t)

theorem sphere_explicit (M : Masses) (e : ℝ) :
    ∃ G : ComplexState → ComplexState, ContDiff ℂ 1 G ∧
      (∀ v : Sphere, G (encode v) = encode (sphereField M e v)) ∧
      ∀ v : ℝ → Sphere, (∀ t, HasDerivAt v (sphereField M e (v t)) t) →
        (∀ t, ‖v t‖ ≤ 1) → ∃ V : ℂ → ComplexState,
          (∀ w : ℂ, |w.im| < width M e → HasDerivAt V (G (V w)) w) ∧
          (∀ t : ℝ, V (t : ℂ) = encode (v t)) ∧
          ∀ w : ℂ, |w.im| < width M e → ‖V w‖ ≤ 2 := by
  obtain ⟨A,B,_,_,he,h⟩ := sphere_explicit_forms M e
  refine ⟨complexField A B,complexField_smooth A B,he,?_⟩
  intro v dv bv
  obtain ⟨V,hd,hv,hb⟩ := h v dv bv
  exact ⟨V,hd,hv,fun w hw => (hb w hw).trans (by norm_num)⟩

end ThreeBody.Space
