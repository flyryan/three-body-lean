module

public import ThreeBody.OneCutoff

/-! # A linear transverse equation with a simple first zero at the limiting lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.EndGap
open ThreeBody.Uniform Cut
variable {M : Masses} {x y a b c h r p v k T S t u d q n : ℝ} {P : Cut.Track} {Y Z : ℝ → ℝ}

/-- Physical time, with the rescaling factor from the focus comparison.
The terminal derivative is only used through the limit from the left. -/
structure Response (M : Masses) (P : Cut.Track) (T : ℝ) (Y Z : ℝ → ℝ) : Prop where
  yc : ContinuousOn Y (Icc 0 T)
  zc : ContinuousOn Z (Icc 0 T)
  one : Y 0 = 1
  zero : Z 0 = 0
  before : ∀ t ∈ Ico 0 T, 0 < Y t
  endY : Y T = 0
  endZ : 0 < Z T
  dy : ∀ t ∈ Ioo 0 T, HasDerivAt Y (-P.rate t * Z t) t
  dz : ∀ t ∈ Ioo 0 T, HasDerivAt Z (P.rate t *
    (drift M (P.x t) (P.p t) (P.v t) * Z t + restoring M (P.x t) (P.p t) * Y t)) t

theorem linear_zero (H : Focus M h T P) :
    ∃ Y Z, Response M P T Y Z := by
  obtain ⟨w,hc,hp,hd⟩ := positive_weight H.time (H.clock.mul H.correction_cont)
  let f t := w t / w 0
  have hf : ContinuousOn f (Icc 0 T) := hc.div_const _
  have hf₀ : f 0 = 1 := div_self (hp _).ne'
  have hf' (t) (ht : t ∈ Ioo 0 T) :
      HasDerivAt f (-f t * (P.rate t * correction M P T t)) t := by
    convert! (hd _ ht).div_const (w 0) using 1
    simp only [Pi.mul_apply,f]
    ring
  refine ⟨fun t => f t * Cut.Y P T t,fun t => f t * eta P T t,
    hf.mul H.Y_cont,hf.mul H.eta_cont,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hf₀,H.Y_start,one_mul]
  · rw [H.eta_start,mul_zero]
  · exact fun t ht => mul_pos (div_pos (hp t) (hp _)) (H.Y_pos ht)
  · simp [Cut.Y]
  · simp only [eta,Cut.Y,ite_eq_right (lt_irrefl _),sub_zero,mul_one]
    exact div_pos (hp _) (hp _)
  · intro t ht
    convert! (hf' _ ht).mul (H.dY (Ioo_subset_Ico_self ht)) using 1
    ring
  intro t ht
  convert! (hf' _ ht).mul (H.dEta (Ioo_subset_Ico_self ht)) using 1
  ring

end ThreeBody.Release.EndGap
