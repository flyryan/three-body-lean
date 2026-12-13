module

public import ThreeBody.FlySpin
public import ThreeBody.EscapeNull

/-! # A five-dimensional set contains every regularized zero-spin binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

/-- At the binary, the lifted velocity has unit length. The third
body's velocity must be parallel to its displacement from the pair. -/
def slice (p : Parameters) : Phase :=
  (0,Complex.exp ((p.2.1:ℂ)*Complex.I),p.1,p.2.2.1 • p.1,p.2.2.2)

def project : Phase →L[ℝ] Coordinates :=
  let f := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ × ℝ)
  let g := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ × ℂ × ℝ)
  let b := (ContinuousLinearMap.fst ℝ ℂ _).comp g
  let a := (ContinuousLinearMap.snd ℝ ℂ _).comp g
  let c := (ContinuousLinearMap.fst ℝ ℂ _).comp a
  let d := (ContinuousLinearMap.fst ℝ ℂ ℝ).comp ((ContinuousLinearMap.snd ℝ ℂ _).comp a)
  f.prod ((Complex.reCLM.comp b).prod (c.prod d))

lemma project_eq (p : Phase) : project p = (root p,(rate p).re,outer p,speed p) := rfl

lemma slice_smooth : ContDiff ℝ 1 slice := by
  have h : ContDiff ℝ 1 (fun p : Parameters => (p.2.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
  unfold slice
  fun_prop

lemma parallel {x y : ℂ} (hx : x ≠ 0) (hc : area x y = 0) : ∃ c : ℝ, c • x = y := by
  unfold area at hc
  by_cases hr : x.re = 0
  · have hi : x.im ≠ 0 := by
      intro h
      exact hx (Complex.ext hr h)
    have he : y.re = 0 := by
      rw [hr,zero_mul,zero_sub,neg_eq_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left hi
    refine ⟨y.im / x.im,?_⟩
    apply Complex.ext <;> simp [Complex.real_smul,hr,he,hi]
  refine ⟨y.re / x.re,?_⟩
  apply Complex.ext
  · simp [Complex.real_smul,hr]
  rw [Complex.real_smul,Complex.im_ofReal_mul,div_mul_eq_mul_div,div_eq_iff hr]
  linarith only [hc]

lemma meets_slice {p : Phase} (hp : p ∈ domain) (hd : defect p = 1)
    (hs : spin p = 0) (hu : root p = 0) : ∃ a, p = slice a := by
  have hm := hp.1
  simp only [minus,base,hu,zero_pow (by decide : 2 ≠ 0),smul_zero,sub_zero] at hm
  have hy := norm_pos_iff.mp hm
  have hw : ‖rate p‖ = 1 := by
    simp [defect,length,hu] at hd
    exact hd.resolve_right (by linarith [norm_nonneg (rate p)])
  have hx : area (outer p) (speed p) = 0 := by
    rw [spin,hu,show area 0 (rate p) = 0 by simp [area]] at hs
    linarith
  obtain ⟨c,hc⟩ := parallel hy hx
  have hh := Complex.norm_mul_exp_arg_mul_I (rate p)
  rw [hw,Complex.ofReal_one,one_mul] at hh
  refine ⟨(outer p,(rate p).arg,c,innerEnergy p),?_⟩
  change p = (0,_,outer p,c • outer p,innerEnergy p)
  rw [hc,hh,← hu]
  rfl

def avoided : Set Coordinates := (bad field domain slice project)ᶜ

theorem dense_avoidance : Dense avoided :=
  seven domain_open field_regular slice_smooth project

theorem collision_null : MeasureTheory.volume (bad field domain slice project) = 0 :=
  seven_volume domain_open field_regular slice_smooth project

end ThreeBody.Release.Escape.Lift
