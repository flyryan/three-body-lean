module

public import ThreeBody.SpaceComplexField
public import ThreeBody.SpaceAnalyticStrip

/-! # Explicit common radius and local holomorphic lifts at every real center -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open Metric
variable {A : Sphere [×8]→L[ℝ] Sphere} {B : Sphere [×10]→L[ℝ] Sphere}
  {K : ℝ}

/-- A uniform lower bound for the half-width, in the sphere parameter. -/
def width (M : Masses) (e : ℝ) : ℝ := (20480 * fieldWeight M e)⁻¹

theorem width_pos (M : Masses) (e : ℝ) : 0 < width M e := by
  unfold width
  have h := fieldWeight_pos M e
  positivity

def zoom (x : ComplexState) (G : ComplexState → ComplexState) (z : ComplexState) :=
  (64:ℂ) • G (around x z)

lemma zoom_budget (hk : 1 ≤ K) (ha : ‖A‖ ≤ 12*K) (hb : ‖B‖ ≤ 39*K)
    {v : Sphere} (hv : ‖v‖ ≤ 1) :
    DiscBound (zoom (encode v) (complexField A B)) (10240*K) (20480*K)⁻¹ := by
  have hkp : 0 < K := zero_lt_one.trans_le hk
  refine ⟨?_, ?_, ?_, by linarith, by positivity, ?_⟩
  · have hd := (complexField_smooth A B).differentiable one_ne_zero
    unfold zoom around
    fun_prop
  · intro z hz
    rw [zoom,norm_smul]
    norm_num
    linarith only [complexField_norm ha hb (around_size hv hz)]
  · intro z w hz hw
    have h := complexField_lip ha hb (around_size hv hz) (around_size hv hw)
    rw [around_dist] at h
    rw [zoom,zoom,← smul_sub,norm_smul]
    norm_num
    linarith only [h, mul_nonneg hkp.le (norm_nonneg (z-w))]
  · exact le_of_eq (by field_simp; ring)

theorem complexField_disk {M : Masses} {e : ℝ} (ha : ‖A‖ ≤ 12 * fieldWeight M e)
    (hb : ‖B‖ ≤ 39 * fieldWeight M e) (a : ℂ) {v : Sphere} (hv : ‖v‖ ≤ 1) :
    ∃ g : ℂ → ComplexState, g a = encode v ∧
      (∀ z ∈ ball a (width M e), ‖g z‖ ≤ 33/32) ∧
      ∀ z ∈ ball a (width M e), HasDerivAt g (complexField A B (g z)) z := by
  have h := zoom_budget (weight_ge M e) ha hb hv
  obtain ⟨g,hg,bg,dg⟩ := h.disk a (x := 0) (by simp)
  refine ⟨fun z => around (encode v) (g z), ?_,
    fun z hz => around_norm ((encode_norm _).trans hv) (bg z hz), ?_⟩
  · simp only [hg,around_zero]
  intro z hz
  have hd := ((dg z hz).const_smul (1/64:ℂ)).const_add (encode v)
  rw [zoom,smul_smul,show (1/64:ℂ)*64=1 by norm_num,one_smul] at hd
  exact hd

end ThreeBody.Space
