module

public import ThreeBody.ActionClock

/-! # Bounds for the kinetic term and the potential on a varying scale -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T t : ℝ} {P : Path E}

/-- Convexity of I(t) - E t² bounds the original inertia by a quadratic. -/
theorem Flight.inertia_cap (H : Flight D T P) (ht : t ∈ Ioo 0 T) :
    P.I t ≤ Dilation.cap T (P.I T/T) (P.h D T) t := by
  let f (u : ℝ) := P.I u - P.h D T*u^2
  have hc : ContinuousOn f (Icc 0 T) :=
    H.inertia_cont.sub (continuousOn_const.mul (continuousOn_id.pow 2))
  have hd (u : ℝ) (hu : u ∈ Ioo t T) : HasDerivAt f (2*P.spent D T u) u := by
    convert! (H.flow u ⟨ht.1.trans hu.1,hu.2⟩).inertia.sub
      (((hasDerivAt_id' u).pow 2).const_mul (P.h D T)) using 1
    norm_num [Path.spent]
    ring
  obtain ⟨u,hu,he⟩ := H.inertia_slope ht
  obtain ⟨v,hv,hv'⟩ := exists_hasDerivAt_eq_slope f (fun a => 2*P.spent D T a) ht.2
    (hc.mono (Icc_subset_Icc_left ht.1.le)) hd
  rw [eq_div_iff (sub_pos.mpr ht.2).ne'] at hv'
  have hm := H.spent_mono ⟨hu.1,hu.2.trans ht.2⟩
    ⟨ht.1.trans hv.1,hv.2⟩ (hu.2.trans hv.1).le
  have hl := mul_le_mul_of_nonneg_right hm (mul_pos ht.1 (sub_pos.mpr ht.2)).le
  apply le_of_mul_le_mul_right _ H.time
  unfold Dilation.cap
  unfold f at hv'
  linarith only [hl,congrArg (fun x => x*(T-t)) he,congrArg (fun x => x*t) hv',
    congrArg (fun x => x*t) (div_mul_cancel₀ (P.I T) H.time.ne')]

namespace Dilation

lemma rescale {p x y z : E} (hp : D.Regular p x) (hy : D.Regular y z) {s : ℝ} (hs : 0 < s) :
    3*s^3*D.V p x ≤ 2*s*D.V y z + s^7*(D.force p x).Q y z := by
  have ha := sq_pos_of_pos hs
  have hr : D.Regular (s^2 • y) (s^2 • z) := by
    intro i
    rw [smul_comm (D.z i) (s^2),← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact mul_pos ha (hy i)
  have h := D.defect_nonneg hp hr
  have hv : D.V (s^2 • y) (s^2 • z) = D.V y z / s^2 :=
    D.V_scale (LinearIsometryEquiv.refl ℝ E) ha _ _
  rw [Euler.defect,hv,Form.Q_scale] at h
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

/-- The square is the difference between the transported velocity and
the velocity prescribed by the comparison tensor. -/
lemma square (r x v : E) {s : ℝ} (hs : 0 < s) (b : ℝ) :
    4*s^3*b*⟪x,r⟫ + 2*s^4*⟪r,v⟫ ≤ s^7*‖r‖^2 + s*‖v‖^2 +
      4*b*⟪x,v⟫ + (4*b^2/s)*‖x‖^2 := by
  have h := sq_nonneg ‖(s^4) • r - (s • v + (2*b) • x)‖
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    real_inner_comm x r,real_inner_comm x v] at h
  field_simp
  linarith only [h]

lemma pair (R : Form) (x y v w : E) {s c m : ℝ}
    (hc : 0 < c) (hs : c ≤ s) (hm : ‖x‖^2+‖y‖^2 ≤ m) (b : ℝ) :
    4*s^3*b*R.Q x y + 2*s^4*(⟪R.X x y,v⟫ + ⟪R.Y x y,w⟫) ≤
      s^7*(‖R.X x y‖^2+‖R.Y x y‖^2) + s*(‖v‖^2+‖w‖^2) +
      4*b*(⟪x,v⟫ + ⟪y,w⟫) + (4*b^2/c)*m := by
  have hp := hc.trans_le hs
  have hb := mul_le_mul (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*b^2) hc hs)
    hm (by positivity) (by positivity)
  rw [Form.eval_inner]
  linarith only [square (R.X x y) x v hp b,square (R.Y x y) y w hp b,hb]

end Dilation
end ThreeBody
