module

public import ThreeBody.SoftArc

/-! # Force sampling and Riccati bounds at arbitrary energy -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}

lemma Euler.matrix_eq (D : Euler ι) (δ k : ℝ) (x y u v : E) :
    (D.matrix δ k x y).Q u v = ∑ i, D.weight δ k x y i * (D.sep u v i)^2 := by
  simp only [Euler.matrix, Form.Q, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Euler.sep,sq_dist]
  ring

lemma Euler.matrix_nonneg (D : Euler ι) (δ : ℝ) (hk : 0 ≤ k) (x y u v : E) :
    0 ≤ (D.matrix δ k x y).Q u v := by
  rw [D.matrix_eq]
  apply Finset.sum_nonneg
  intro i _
  have h := D.pos i
  unfold Euler.weight
  positivity

/-- A full-rank arc with zero angular momentum. No energy restriction is imposed. -/
structure Fan (D : Euler ι) (δ k T : ℝ) (P : Path E) : Prop where
  scale : 0 < k
  flow : ∀ t ∈ Ioo 0 T, Dynamics D δ k P t
  free : Unaligned P T
  still : ∀ t ∈ Ioo 0 T, ∀ u z, spin P u z t = 0

namespace Fan
variable (H : Fan D δ k T P)
include H
lemma rep {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.v t = (P.tensor t).X (P.x t) (P.y t) ∧
    P.w t = (P.tensor t).Y (P.x t) (P.y t) :=
  P.representation (H.free t ht) (H.still t ht)

lemma jet {t : ℝ} (ht : t ∈ Ioo 0 T) : Form.Jet P.tensor (D.matrix δ k (P.x t) (P.y t)) t := by
  have hx := ((H.flow t ht).dx).differentiableAt
  have hy := ((H.flow t ht).dy).differentiableAt
  have hv := ((H.flow t ht).dv).differentiableAt
  have hw := ((H.flow t ht).dw).differentiableAt
  have ha := ((H.flow t ht).dx).norm_sq.differentiableAt
  have hb := hx.inner ℝ hy
  have hc := ((H.flow t ht).dy).norm_sq.differentiableAt
  have hi : DifferentiableAt ℝ (fun s => (P.detGram s)⁻¹) t :=
    ((ha.mul hc).sub (hb.pow 2)).inv (H.free t ht).ne'
  have hl : DifferentiableAt ℝ P.left t := hi.smul ((hc.smul hx).sub (hb.smul hy))
  have hr : DifferentiableAt ℝ P.right t := hi.smul ((ha.smul hy).sub (hb.smul hx))
  apply form_jet (H.free t ht) ((H.flow t ht).dx) ((H.flow t ht).dy) ((H.flow t ht).dv) ((H.flow t ht).dw)
    (hv.inner ℝ hl) (hw.inner ℝ hl) (hw.inner ℝ hr)
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact H.rep hs

lemma barrier_decreasing (x y : E) (a : ℝ) :
    AntitoneOn (Form.barrier P.tensor x y a) (Ioo 0 T) := by
  apply anti_open (fun t ht => (H.jet ht).barrier_deriv x y a)
  intro t _
  linarith only [(P.tensor t).square_bound (t-a) x y,
    mul_nonneg (sq_nonneg (t-a)) (D.matrix_nonneg δ H.scale.le (P.x t) (P.y t) x y)]

lemma upper {t : ℝ} (ht : t ∈ Ioo 0 T) (x y : E) :
    (P.tensor t).Q x y ≤ (‖x‖^2 + ‖y‖^2) / t := by
  have h : Form.barrier P.tensor x y 0 t ≤ 0 := by
    apply le_of_tendsto ((Form.origin_cont P.tensor x y t).continuousWithinAt
      (s := Ioi 0) (x := 0)).tendsto
    filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
    have h := H.barrier_decreasing x y a ⟨ha.1,ha.2.trans ht.2⟩ ht ha.2.le
    simpa only [Form.barrier,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using h
  rw [le_div_iff₀ ht.1]
  apply le_of_mul_le_mul_left _ ht.1
  simp only [Form.barrier,sub_zero] at h
  linarith only [h]

lemma lower {t : ℝ} (ht : t ∈ Ioo 0 T) (x y : E) :
    -(‖x‖^2 + ‖y‖^2)/(T-t) ≤ (P.tensor t).Q x y := by
  have h : 0 ≤ Form.barrier P.tensor x y T t := by
    apply ge_of_tendsto ((Form.origin_cont P.tensor x y t).continuousWithinAt
      (s := Iio T) (x := T)).tendsto
    filter_upwards [Ioo_mem_nhdsLT ht.2] with a ha
    have h := H.barrier_decreasing x y a ht ⟨ht.1.trans ha.1,ha.2⟩ ha.1.le
    simpa only [Form.barrier,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,sub_zero] using h
  rw [div_le_iff₀ (sub_pos.mpr ht.2)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  unfold Form.barrier at h
  linarith only [h]


lemma a_bound {t : ℝ} (ht : t ∈ Ioo 0 T) :
    -(1:ℝ)/(T-t) ≤ (P.tensor t).a ∧ (P.tensor t).a ≤ 1/t := by
  have h : 0 < ‖P.x t‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by
    intro he
    have hh := H.free t ht
    simp [Path.detGram,he] at hh))
  have hl := H.lower ht (P.x t) 0
  have hu := H.upper ht (P.x t) 0
  simp only [Form.Q,norm_zero,inner_zero_right,mul_zero,add_zero,
    zero_pow (by decide : 2 ≠ 0)] at hl hu
  constructor
  · apply le_of_mul_le_mul_right _ h
    rw [div_mul_eq_mul_div,neg_one_mul]
    exact hl
  · apply le_of_mul_le_mul_right _ h
    rw [div_mul_eq_mul_div,one_mul]
    exact hu

/-- An interior time interval contains a sample at which the force coefficient is bounded. -/
lemma sample {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a < b) :
    ∃ t ∈ Ioo a b, (b-a)*(D.matrix δ k (P.x t) (P.y t)).a ≤ 1/a+1/(T-b) := by
  let f (t : ℝ) := (P.tensor t).a
  let g (t : ℝ) := ((P.tensor t).flow (D.matrix δ k (P.x t) (P.y t))).a
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (g t) t :=
    (H.jet ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩).da
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hab
    (fun _ h => (hd _ h).continuousAt.continuousWithinAt)
    (fun _ h => hd _ (Ioo_subset_Icc_self h))
  refine ⟨t,ht,?_⟩
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  have hl := (H.a_bound ⟨ha.trans hab,hb⟩).1
  have hu := (H.a_bound ⟨ha,hab.trans hb⟩).2
  rw [neg_div] at hl
  unfold f g Form.flow Form.sq at he
  dsimp only at he
  linarith only [he,hl,hu,mul_nonneg (sub_pos.mpr hab).le
    (add_nonneg (sq_nonneg (P.tensor t).a) (sq_nonneg (P.tensor t).b))]

end Fan

end ThreeBody
