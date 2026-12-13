module

public import ThreeBody.NewtonDrop

/-! # Every ordinary release from rest has zero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {F : Gaps} {T t : ℝ} {q v : ℝ → Bodies E}

namespace Drop
variable (H : Drop M T q v)
include H

lemma columns (h : M.Represents F) (ht : t ∈ Icc 0 T) :
    Dynamics F.frame 0 1 (massColumns F q v) t := by
  have hv := F.project_deriv (H.speed t ht)
  have ha := F.project_deriv (H.newton t ht)
  rw [M.project_accel h] at ha
  have hg := ordinary_triangle M (H.rank t ht)
  refine ⟨Variational.safe_zero (regular_columns F hg),hv.fst,hv.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    exact ha.fst
  rw [F.frame.matrix_zero]
  exact ha.snd

theorem no_spin (ht : t ∈ Icc 0 T) (u z : E) : M.angular (q t) (v t) u z = 0 := by
  obtain ⟨F,h⟩ := M.exists_euler
  have hd (a : ℝ) (ha : a ∈ Icc 0 T) := (H.columns h ha).angular u z
  rw [Masses.angular_eq h q v u z t]
  have hs := constant_of_has_deriv_right_zero (f := spin (massColumns F q v) u z)
    (a := 0) (b := T) (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (Ico_subset_Icc_self ha)).hasDerivWithinAt) t ht
  rw [hs,← Masses.angular_eq h q v u z 0,H.rest]
  simp [Masses.angular,Masses.relative,components]

theorem segment : Axis.Segment M T q v :=
  ⟨fun t ht => (H.speed t (Ico_subset_Icc_self ht)).continuousAt.continuousWithinAt,
    fun t ht => (H.newton t (Ico_subset_Icc_self ht)).continuousAt.continuousWithinAt,
    fun t ht => H.rank t (Ico_subset_Icc_self ht),
    fun t ht => H.speed t (Ioo_subset_Icc_self ht),
    fun t ht => H.newton t (Ioo_subset_Icc_self ht),
    fun _ ht => H.no_spin (Ioo_subset_Icc_self ht)⟩

theorem cycle : Drop (Relabel.next M) T (fun t => Relabel.cycle (q t))
    (fun t => Relabel.cycle (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => Relabel.cycle_rank (H.rank t h),?_,?_⟩
  · intro a ha
    have hh := H.speed a ha
    exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)
  intro a ha
  rw [← Relabel.cycle_accel]
  have hh := H.newton a ha
  exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)

theorem reverse : Drop (Relabel.reverse M) T (fun t => Relabel.flip (q t))
    (fun t => Relabel.flip (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => Relabel.flip_rank (H.rank t h),?_,?_⟩
  · intro a ha
    have hh := H.speed a ha
    exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)
  intro a ha
  rw [← Relabel.flip_accel]
  have hh := H.newton a ha
  exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)

end Drop
end ThreeBody.Release
