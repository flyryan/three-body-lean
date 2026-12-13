module

public import ThreeBody.FallMetric

/-! # The scaled equations in physical time, including both endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

namespace Flat
open Submodule
variable {z w : ℝ → State E} {R B : ℝ → Form} {e f : E}

lemma width_deriv (e : E) (H : HasDerivAt q V t) :
    HasDerivAt (fun t => width e (q t)) (width e V) t := by
  simpa only [width,inner_zero_left,add_zero,Pi.sub_apply] using!
    (hasDerivAt_const t e).inner ℝ (HasDerivAt.sub (show HasDerivAt (fun s => (q s).2.2) V.2.2 t from H.snd.snd)
      (show HasDerivAt (fun s => (q s).1) V.1 t from H.fst))

lemma gap_deriv (e : E) (H : HasDerivAt q V t) :
    HasDerivAt (fun t => nearGap e (q t)) (nearGap e V) t := by
  simpa only [nearGap,leftGap,inner_zero_left,add_zero,Pi.sub_apply] using!
    (hasDerivAt_const t e).inner ℝ (HasDerivAt.sub (show HasDerivAt (fun s => (q s).2.1) V.2.1 t from H.snd.fst)
      (show HasDerivAt (fun s => (q s).1) V.1 t from H.fst))

namespace Directed
variable (D : Directed M h T F z R e)
include D

lemma dr (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => width e (z t).1) (width e (z t).2) t :=
  width_deriv e (D.flow t ht).2.fst

lemma db (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => nearGap e (z t).1) (nearGap e (z t).2) t :=
  gap_deriv e (D.flow t ht).2.fst

lemma dscale (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => scale (width e (z t).1)) (-3/2 * contraction e (z t).1 (z t).2) t := by
  have hr := D.span_pos ht
  have hs := sqrt_pos.mpr hr
  convert! (D.dr ht).mul ((D.dr ht).sqrt hr.ne') using 1
  unfold contraction
  field_simp
  rw [sq_sqrt hr.le]
  ring

lemma dx (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => ratio e (z t).1)
      ((scale (width e (z t).1))⁻¹ * speed e (z t).1 (z t).2) t := by
  have hr := D.span_pos ht
  have hs := sqrt_pos.mpr hr
  convert! (D.db ht).div (D.dr ht) hr.ne' using 1
  unfold speed ratio scale
  field_simp

lemma dv (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => contraction e (z t).1 (z t).2)
      ((scale (width e (z t).1))⁻¹ * (Cut.g M (ratio e (z t).1) -
        contraction e (z t).1 (z t).2 ^ 2/2)) t := by
  have hr := D.span_pos ht
  have hs := sqrt_pos.mpr hr
  have ha : HasDerivAt (fun t => width e (z t).2) (width e (M.accel (z t).1)) t :=
    width_deriv e (D.flow t ht).2.snd
  rw [(D.force ht).1] at ha
  convert! (((D.dr ht).sqrt hr.ne').mul ha).neg using 1
  unfold contraction scale
  field_simp
  rw [sq_sqrt hr.le]
  ring

lemma dp (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => speed e (z t).1 (z t).2)
      ((scale (width e (z t).1))⁻¹ * (Cut.W M (ratio e (z t).1) +
        contraction e (z t).1 (z t).2 * speed e (z t).1 (z t).2/2)) t := by
  have hr := D.span_pos ht
  have hs := sqrt_pos.mpr hr
  have ha : HasDerivAt (fun t => width e (z t).2) (width e (M.accel (z t).1)) t :=
    width_deriv e (D.flow t ht).2.snd
  have hb : HasDerivAt (fun t => nearGap e (z t).2) (nearGap e (M.accel (z t).1)) t :=
    gap_deriv e (D.flow t ht).2.snd
  rw [(D.force ht).1] at ha
  rw [(D.force ht).2] at hb
  convert! ((D.dr ht).sqrt hr.ne').mul (hb.sub ((D.dx ht).mul ha)) using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  unfold contraction speed scale
  field_simp
  rw [sq_sqrt hr.le]
  ring

end Directed

end Flat

end Edge

end ThreeBody.Release
