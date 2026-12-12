module

public import ThreeBody.ArcLimit
public import ThreeBody.First

/-! # Restoring physical time after the variational construction -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]
variable {D : Euler ι} {P : Path E} {δ k T : ℝ}


def Euler.Path.physical (P : Path E) (T : ℝ) : Path E :=
  ⟨fun t => P.x (t/T),fun t => P.y (t/T),fun t => T⁻¹ • P.v (t/T),fun t => T⁻¹ • P.w (t/T)⟩

lemma Euler.matrix_scaled (D : Euler ι) (k : ℝ) (x y : E) :
    D.matrix 0 k x y = ⟨k*(D.force x y).a,k*(D.force x y).b,k*(D.force x y).c⟩ := by
  simp only [matrix,force,weight,distSq,zero_add,sep,Real.sqrt_sq (norm_nonneg _),
    lam,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

lemma restore {x : ℝ → E} {v : E} {t : ℝ} (h : HasDerivAt x v (t/T)) :
    HasDerivAt (fun s => x (s/T)) (T⁻¹ • v) t := by
  simpa only [Function.comp_def,one_div] using! h.scomp t ((hasDerivAt_id' t).div_const T)

namespace Euler.Path
variable (P : Path E)
lemma x_end (h : 0 < T) : (P.physical T).x T = P.x 1 := by simp [physical,h.ne']
lemma y_end (h : 0 < T) : (P.physical T).y T = P.y 1 := by simp [physical,h.ne']
lemma zeta_at (h : 0 < T) (t : ℝ) : (P.physical T).zeta (T*t) = P.zeta t := by
  simp only [zeta,I,detGram,physical,mul_div_cancel_left₀ _ h.ne']

lemma radial_eq (t : ℝ) : (P.physical T).radial t = T⁻¹ * P.radial (t/T) := by
  simp only [radial,physical,real_inner_smul_right,mul_add]

lemma radial_at (h : 0 < T) (t : ℝ) : (P.physical T).radial (T*t) = T⁻¹ * P.radial t := by
  rw [radial_eq,mul_div_cancel_left₀ _ h.ne']

lemma speed_eq (T t : ℝ) : (P.physical T).energy2 t = T⁻¹^2 * P.energy2 (t/T) := by
  simp only [energy2,physical,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_add]
end Euler.Path

lemma Dynamics.restore {t : ℝ} (H : Dynamics D 0 (T^2) P (t/T)) (ht : 0 < T) :
    Dynamics D 0 1 (P.physical T) t := by
  refine ⟨H.safe,ThreeBody.restore H.dx,ThreeBody.restore H.dy,?_,?_⟩
  · have hh := (ThreeBody.restore H.dv).const_smul T⁻¹
    rw [D.matrix_scaled] at hh
    simp only [Form.X,smul_neg,smul_add,smul_smul,← mul_assoc,
      show T⁻¹*T⁻¹*T^2 = 1 by field_simp,one_mul] at hh
    rw [D.matrix_zero]
    exact hh
  have hh := (ThreeBody.restore H.dw).const_smul T⁻¹
  rw [D.matrix_scaled] at hh
  simp only [Form.Y,smul_neg,smul_add,smul_smul,← mul_assoc,
    show T⁻¹*T⁻¹*T^2 = 1 by field_simp,one_mul] at hh
  rw [D.matrix_zero]
  exact hh

namespace Variational
lemma shorter (ht : 0 < T) {s : ℝ} (hs : s ∈ Ioo 0 T) : s/T ∈ inside :=
  ⟨div_pos hs.1 ht,(div_lt_one ht).mpr hs.2⟩

lemma scaled_time (ht : 0 < T) {s : ℝ} (hs : s ∈ inside) : T*s ∈ Ioo 0 T :=
  ⟨mul_pos ht hs.1,mul_lt_of_lt_one_right ht hs.2⟩

omit [InnerProductSpace ℝ E] in
lemma physical_cont {x : ℝ → E} (ht : 0 < T) (hx : ContinuousOn x unit) :
    ContinuousOn (fun s => x (s/T)) (Icc 0 T) :=
  hx.comp (continuousOn_id.div_const T)
    (fun _ hs => ⟨div_nonneg hs.1 ht.le,(div_le_one ht).mpr hs.2⟩)

lemma LimitArc.motion (H : LimitArc T P) : Motion equal T (P.physical T) := by
  have hh (t : ℝ) (ht : t ∈ Ioo 0 T) := (H.flow _ (shorter H.time ht)).restore H.time
  refine ⟨H.time,by simp [Path.physical,H.x0],by simp [Path.physical,H.y0],
    physical_cont H.time H.xc,physical_cont H.time H.yc,?_,fun _ ht => (hh _ ht).dx,
    fun _ ht => (hh _ ht).dy,?_,?_,?_⟩
  · intro t ht i
    have hr := (hh t ht).safe i
    rw [Euler.distSq,zero_add] at hr
    exact lt_of_le_of_ne (norm_nonneg _) (fun he => (ne_of_gt hr) (by
      rw [Euler.sep,← he,zero_pow (by decide : 2 ≠ 0)]))
  · intro t ht
    simpa only [Euler.matrix_zero] using (hh t ht).dv
  · intro t ht
    simpa only [Euler.matrix_zero] using (hh t ht).dw
  intro t ht
  rw [Path.speed_eq,H.zero _ (shorter H.time ht),Euler.soft_zero]
  simp only [Path.physical]
  have hp := H.time
  field_simp

lemma Track.limitArc (H : Track 0 T P) : LimitArc T P :=
  ⟨H.time,H.x0,H.y0,H.xc,H.yc,H.flow,H.zero,H.fan.spread,H.still⟩

lemma Track.physical_free (H : Track 0 T P) : Unaligned (P.physical T) T :=
  fun _ ht => H.free _ (shorter H.time ht)

lemma Track.early_obstruction (H : Track 0 T P) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : 33*b ≤ 1)
    (hz : P.zeta a ≤ 1/20) (hd : 10*P.radial a ≤ P.radial b) : False := by
  have hp := H.time
  apply H.limitArc.motion.close_to_line H.physical_free (mul_pos hp ha)
    (mul_lt_mul_of_pos_left hab hp)
  · linarith only [mul_le_mul_of_nonneg_left hb hp.le]
  · rwa [Path.zeta_at P hp]
  rw [Path.radial_at P hp, Path.radial_at P hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hp.le)

end Variational

end ThreeBody
