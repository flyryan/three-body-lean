module

public import ThreeBody.PhysicalShapeForce
public import ThreeBody.PhysicalDuration

/-! # A weighted rate of change of normalized area -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Euler (Path)
open Round

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V Z : Bodies E} {M : Masses} {T t : ℝ} {F : Gaps}

namespace Masses
variable (M : Masses)

/-- The fixed-reference comparison divided by the squared common
side of the equilateral reference. It uses only physical data. -/
def shapeRate (Q V : Bodies E) := M.factor * gain Q V / (2*(sides Q).det)

lemma shape_rate_eq (Q V : Bodies E) (hq : triangle Q) :
    Round.rate Q V * (M.factor * half Q) = 2 * score Q * M.shapeRate Q V := by
  have h := det_pos hq
  have hk := Round.half_pos hq
  unfold Round.rate shapeRate score
  field_simp

lemma small (Q : Bodies E) : 2*M.light * half Q ≤ M.spread Q := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨ha,hb,hc⟩ := M.light_le h
  rw [half_eq]
  simp only [spread,relative,real_inner_self_eq_norm_sq,← h.1,← h.2.1,← h.2.2.1]
  unfold Uniform.sumSq Uniform.d12 Uniform.d23 Uniform.d13
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg ‖Q.2.1-Q.1‖),
    mul_le_mul_of_nonneg_right hb (sq_nonneg ‖Q.2.2-Q.2.1‖),
    mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Q.2.2-Q.1‖)]

lemma large (Q : Bodies E) : M.light * M.spread Q ≤ M.factor * half Q := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨ha,hb,hc⟩ := M.light_le h
  have ha' : 2*M.light*F.p ≤ M.factor := by
    rw [← M.factor_eq h,F.dsq]
    linarith only [mul_le_mul_of_nonneg_right hb F.hp.le,
      mul_le_mul_of_nonneg_right hc F.hp.le,mul_pos F.hq F.hs]
  have hb' : 2*M.light*F.q ≤ M.factor := by
    rw [← M.factor_eq h,F.dsq]
    linarith only [mul_le_mul_of_nonneg_right ha F.hq.le,
      mul_le_mul_of_nonneg_right hc F.hq.le,mul_pos F.hp F.hs]
  have hc' : 2*M.light*F.s ≤ M.factor := by
    rw [← M.factor_eq h,F.dsq]
    linarith only [mul_le_mul_of_nonneg_right ha F.hs.le,
      mul_le_mul_of_nonneg_right hb F.hs.le,mul_pos F.hp F.hq]
  rw [half_eq]
  simp only [spread,relative,real_inner_self_eq_norm_sq,← h.1,← h.2.1,← h.2.2.1]
  unfold Uniform.sumSq Uniform.d12 Uniform.d23 Uniform.d13
  linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg ‖Q.2.1-Q.1‖),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg ‖Q.2.2-Q.2.1‖),
    mul_le_mul_of_nonneg_right hc' (sq_nonneg ‖Q.2.2-Q.1‖)]

end Masses

theorem Flight.shape_rate {P : Path E} (H : Flight F.frame T P) (h : M.Represents F)
    (hq : triangle Q) (he : Uniform.equilateral Z)
    (hx : P.x T = (F.project Q).1) (hy : P.y T = (F.project Q).2)
    (hv : F.project V = (-P.v T,-P.w T)) :
    P.drift (F.project Z).1 (F.project Z).2 T = Uniform.d12 Z*M.shapeRate Q V := by
  have hd : P.detGram T = F.d^2*(sides Q).det := by
    rw [Path.detGram,hx,hy]
    exact F.area_formula (leftGap Q) (rightGap Q)
  have hk := H.gain_eq he hx hy hv
  rw [hd,show F.d^4 = (F.d^2)^2 by ring] at hk
  rw [Masses.shapeRate,← M.factor_eq h]
  have ht := det_pos hq
  have hf := F.dpos
  field_simp
  apply mul_left_cancel₀ (sq_pos_of_pos hf).ne'
  linarith only [hk]

theorem Flight.drift_force {ι : Type*} [Fintype ι] {P : Path E} {D : Euler ι}
    (H : Flight D T P) (u v : E) (ht : t ∈ Ioo 0 T) :
    P.I t * (D.force (P.x t) (P.y t)).Q u v - (‖u‖^2+‖v‖^2)*D.V (P.x t) (P.y t) ≤
      P.driftRate D u v t := by
  have hi := H.positive_size (Ioo_subset_Ioc_self ht)
  apply le_of_mul_le_mul_left _ hi
  unfold Path.driftRate
  linarith only [mul_le_mul_of_nonneg_left (P.kinetic_gap hi)
    (show 0 ≤ ‖u‖^2+‖v‖^2 by positivity),
    (P.tensor t).tensor_square u v hi (P.radial t)]

end ThreeBody
