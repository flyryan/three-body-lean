module

public import ThreeBody.CompactCurves

/-! # Convex interpolation and tests realized by continuous forcing -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
namespace Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : E} {x y v g : ℝ → E} {K L r : ℝ} {A : ℝ → ℝ}

lemma Kinetic.congr (H : Kinetic p x K) (h : EqOn y x unit) : Kinetic p y K := by
  refine ⟨(h left).trans H.start,(h right).trans H.finish,H.cont.congr h,?_,?_⟩
  · intro a ha b hb hab; rw [h ha,h hb]; exact H.chord _ ha _ hb hab
  intro z v g A Y t ht
  have hh : work g y z = work g x z := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro s hs; simp only [h hs]
  rw [hh,h ht]
  exact H.compare _ _ _ _ Y _ ht

lemma Test.kinetic (H : Test p x v g A) : Kinetic p x (A 1) := by
  have hh : Certificate x A 0 :=
    ⟨H.xc.continuousOn,H.ac.continuousOn,fun t ht _ => ⟨_,H.dx t ht,H.da t ht⟩⟩
  exact hh.kinetic H.start H.finish H.zero

lemma straight (p : E) : Kinetic p (fun t => t • p) (‖p‖^2/2) := by
  let A (t : ℝ) := t*(‖p‖^2/2)
  have h : Certificate (fun t => t • p) A 0 := by
    refine ⟨by fun_prop,by unfold A; fun_prop,?_⟩
    intro t _ _
    exact ⟨p,by simpa using (hasDerivAt_id' t).smul_const p,
      by simpa using (hasDerivAt_id' t).mul_const (‖p‖^2/2)⟩
  simpa [A] using h.kinetic (by simp) (by simp : (1:ℝ) • p = p) (by simp [A])

def mix (r : ℝ) (x y : ℝ → E) (t : ℝ) := (1-r) • x t + r • y t

lemma mix_norm (hr : r ∈ unit) (x y : E) :
    ‖(1-r) • x + r • y‖^2 ≤ (1-r)*‖x‖^2 + r*‖y‖^2 := by
  have h := mul_nonneg (mul_nonneg hr.1 (sub_nonneg.mpr hr.2)) (sq_nonneg ‖x-y‖)
  rw [norm_sub_sq_real] at h
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  linarith only [h]

lemma mix_sub (r : ℝ) (x y z : E) :
    (1-r) • x + r • y - z = (1-r) • (x-z) + r • (y-z) := by module

lemma work_mix {z : ℝ → E} (hg : Continuous g) (hz : Continuous z)
    (hx : ContinuousOn x unit) (hy : ContinuousOn y unit) (r : ℝ) :
    work g (mix r x y) z = (1-r)*work g x z + r*work g y z := by
  have hi {x : ℝ → E} (h : ContinuousOn x unit) :
      IntervalIntegrable (fun t => ⟪g t,x t-z t⟫) volume 0 1 :=
    (show ContinuousOn (fun t => ⟪g t,x t-z t⟫) (uIcc 0 1) by
      rw [uIcc_of_le zero_le_one]
      exact hg.continuousOn.inner (h.sub hz.continuousOn)).intervalIntegrable
  simp only [work,mix,mix_sub,inner_add_right,real_inner_smul_right]
  rw [intervalIntegral.integral_add ((hi hx).const_mul _) ((hi hy).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

lemma Kinetic.mix (H : Kinetic p x K) (G : Kinetic p y L) (hr : r ∈ unit) :
    Kinetic p (Variational.mix r x y) ((1-r)*K+r*L) := by
  refine ⟨by simp [Variational.mix,H.start,G.start],?_,
    (continuousOn_const.smul H.cont).add (continuousOn_const.smul G.cont),?_,?_⟩
  · rw [Variational.mix,H.finish,G.finish,← add_smul,sub_add_cancel,one_smul]
  · intro a ha b hb hab
    have he : Variational.mix r x y b - Variational.mix r x y a =
        (1-r) • (x b-x a) + r • (y b-y a) := by unfold Variational.mix; module
    rw [he]
    linarith only [mix_norm hr (x b-x a) (y b-y a),
      mul_le_mul_of_nonneg_left (H.chord _ ha _ hb hab) (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left (G.chord _ ha _ hb hab) hr.1]
  intro z v g A Y t ht
  rw [work_mix Y.gc Y.xc H.cont G.cont,Variational.mix,mix_sub]
  linarith only [mix_norm hr (x t-z t) (y t-z t),
    mul_le_mul_of_nonneg_left (H.compare z v g A Y t ht) (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left (G.compare z v g A Y t ht) hr.1]

variable [CompleteSpace E]

def primitive (u : ℝ → E) (t : ℝ) := ∫ s in (0:ℝ)..t, u s

lemma primitive_deriv (hg : Continuous g) (t : ℝ) : HasDerivAt (primitive g) (g t) t :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma primitive_cont (hg : Continuous g) : Continuous (primitive g) :=
  continuous_iff_continuousAt.mpr fun t => (primitive_deriv hg t).continuousAt

lemma forced_test (p : E) (hg : Continuous g) : ∃ x v A, Test p x v g A := by
  let a := p - primitive (primitive g) 1
  let v (t : ℝ) := a + primitive g t
  let x (t : ℝ) := t • a + primitive (primitive g) t
  have hv : Continuous v := continuous_const.add (primitive_cont hg)
  have hk : Continuous (fun t => ‖v t‖^2/2) := (hv.norm.pow 2).div_const _
  refine ⟨x,v,primitive (fun t => ‖v t‖^2/2),by simp [x,primitive],
    by simp [x,a],(continuous_id.smul continuous_const).add
      (primitive_cont (primitive_cont hg)),hv,hg,primitive_cont hk,?_,
    fun t _ => (primitive_deriv hg t).const_add a,fun t _ => primitive_deriv hk t,by simp [primitive]⟩
  intro t _
  have ha : HasDerivAt (fun t : ℝ => t • a) a t :=
    by simpa using (hasDerivAt_id' t).smul_const a
  exact ha.add (primitive_deriv (primitive_cont hg) t)

end Variational

end ThreeBody
