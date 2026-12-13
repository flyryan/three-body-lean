module

public import ThreeBody.BrakeArc

/-! # Decrease of the inertia before the first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma force_strict [Nonempty ι] {x y u v : E} (h : D.Regular x y)
    (g : D.Regular u v) : 0 < (D.force x y).Q u v := by
  rw [Euler.force_eq]
  exact Finset.sum_pos (fun i _ =>
    mul_pos (div_pos (D.pos i) (pow_pos (h i) _)) (sq_pos_of_pos (g i))) Finset.univ_nonempty

namespace Arc
variable (H : Arc D T P)
include H

lemma fixed_cont (x y : E) : ContinuousOn (fun s => (P.tensor s).Q x y) (Ico 0 T) :=
  fun t ht => (tensor_continuous (H.flow t ht) (H.rank t ht)
    (continuousAt_const (y := x)) (continuousAt_const (y := y))).continuousWithinAt

theorem nonpos (ht : t ∈ Ico 0 T) (x y : E) : (P.tensor t).Q x y ≤ 0 := by
  have hm : AntitoneOn (fun s => (P.tensor s).Q x y) (Ico 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ico _ _)
      (H.fixed_cont x y)
    · rw [interior_Ico]
      exact fun _ hu => ((H.fan.jet hu).fixed x y).differentiableAt.differentiableWithinAt
    rw [interior_Ico]
    intro u hu
    rw [((H.fan.jet hu).fixed x y).deriv,Euler.matrix_zero]
    exact sub_nonpos.mpr ((neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
      (D.force_nonneg _ _ _ _))
  exact (hm H.start ht ht.1).trans (H.initial x y)

theorem strictly_negative [Nonempty ι] (ht : t ∈ Ioo 0 T) {x y : E}
    (h : D.Regular x y) : (P.tensor t).Q x y < 0 := by
  have hm : StrictAntiOn (fun s => (P.tensor s).Q x y) (Ico 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
      (H.fixed_cont x y)
    rw [interior_Ico]
    intro u hu
    rw [((H.fan.jet hu).fixed x y).deriv,Euler.matrix_zero]
    exact sub_neg.mpr ((neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans_lt
      (force_strict (H.regular (Ioo_subset_Ico_self hu)) h))
  exact (hm H.start (Ioo_subset_Ico_self ht) ht.1).trans_le (H.initial x y)

theorem falling [Nonempty ι] (ht : t ∈ Ioo 0 T) : P.radial t < 0 := by
  rw [← H.radial_form (Ioo_subset_Ico_self ht)]
  exact H.strictly_negative ht (H.regular (Ioo_subset_Ico_self ht))

theorem moving [Nonempty ι] (ht : t ∈ Ioo 0 T) : 0 < P.energy2 t := by
  have hh := H.falling ht
  by_contra! h
  unfold Path.energy2 at h
  obtain ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
    (le_antisymm h (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  simp [Path.radial,norm_eq_zero.mp (sq_eq_zero_iff.mp ha),
    norm_eq_zero.mp (sq_eq_zero_iff.mp hb)] at hh

theorem decreasing [Nonempty ι] : StrictAntiOn P.I (Icc 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((H.xc.norm.pow 2).add (H.yc.norm.pow 2))
  rw [interior_Icc]
  intro t ht
  have hf := H.flow t (Ioo_subset_Ico_self ht)
  have he : HasDerivAt P.I (2*P.radial t) t := by
    convert! hf.dx.norm_sq.add hf.dy.norm_sq using 1
    unfold Path.radial
    ring
  change deriv P.I t < 0
  rw [he.deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (H.falling ht)

end Arc

end ThreeBody.Brake
