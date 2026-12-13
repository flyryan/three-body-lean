module

public import ThreeBody.ClockEquality
public import ThreeBody.RadialDecision

/-! # Time to total collapse from the measured inward dilation -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped Topology
namespace ThreeBody
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {C : Arc} {T e : ℝ} {q v : ℝ → Bodies E} {W : ℝ → ℝ}
variable {Q V : Bodies E} {z : E}

namespace Sundman.Total
variable (H : Total M T q v)
include H

lemma potential_input (hc : C.k = kappa M)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (hg : ordinary (q t)) :
    C.k ≤ (M.spread (v t)/2-M.energyOf (q 0) (v 0))*√(M.spread (q t)) := by
  rw [hc,← H.conservation (Ioo_subset_Ico_self ht) hg]
  simp only [Masses.energyOf,sub_sub_cancel]
  exact minimum M hg

lemma radial_input
    (A : Approach T e (fun t => ordinary (q t))
      (fun t => M.spread (q t)) W (fun t => M.spread (v t)))
    (t : ℝ) (ht : t ∈ Ioo 0 T) (hg : ordinary (q t)) :
    (W t+e*t)^2 ≤ M.spread (q t) * M.spread (v t) := by
  have hh := (A.size_deriv _ ht hg).unique (M.spread_deriv (H.speed t ht hg))
  have hr : W t+e*t = M.relative (q t) (v t) := by
    unfold Masses.inward at hh
    linarith only [hh]
  obtain ⟨F,hF⟩ := M.exists_euler
  have hi := H.earlier t (Ioo_subset_Ico_self ht)
  rw [M.spread_eq hF] at hi
  rw [hr,M.spread_eq hF,M.spread_eq hF,M.relative_eq hF]
  exact (massColumns F q v).kinetic_gap (t := t) hi

/-- Requires only a lower bound on centered energy. -/
theorem velocity_deadline (hc : C.k = kappa M) (he : C.e ≤ M.energyOf (q 0) (v 0)) :
    C.reading (M.spread (q 0)) (M.inward (q 0) (v 0)) ≤ T := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have h := Arc.estimate_le A he (H.potential_input hc) (H.radial_input A)
    (left_mem_Ico.mpr H.time)
  simpa only [Arc.estimate,hw,mul_zero,add_zero,zero_add,Masses.inward] using h

/-- At the exact energy the lower bound can only be attained at
equilateral, purely radial initial data, even if earlier lineups are allowed. -/
theorem deadline_rigid (hc : C.k = kappa M) (he : C.e = M.energyOf (q 0) (v 0))
    (ht : T ≤ C.reading (M.spread (q 0)) (M.inward (q 0) (v 0))) :
    Uniform.equilateral (q 0) ∧ Radial (q 0) (v 0) (rate M (q 0) (v 0)) := by
  obtain ⟨W,hw,A⟩ := H.scalar
  have hu : Continuous (M.spread (E := E)) := by
    unfold Masses.spread Masses.relative
    fun_prop
  obtain ⟨hs,hk⟩ := Arc.exact_start A he (H.potential_input hc) (H.radial_input A)
    (by simpa only [Arc.estimate,hw,mul_zero,add_zero,zero_add,Masses.inward])
    ((hu.tendsto _).comp H.velocities)
  rw [hc] at hk
  simp only [Masses.energyOf,sub_sub_cancel] at hk
  rw [hw] at hs
  refine ⟨(minimum_iff M H.start).mp hk.le,Radial.of_equality (size_pos M H.start) ?_⟩
  rw [Masses.inward,neg_sq,hs]

end Sundman.Total

theorem Collapse.velocity_deadline (H : Collapse M Q z T V)
    (hc : C.k = kappa M) (he : C.e ≤ M.energyOf Q V) :
    C.reading (M.spread Q) (M.inward Q V) ≤ T := by
  obtain ⟨_,q,v,h,rfl,rfl⟩ := H
  exact (of_fall h).velocity_deadline hc he

end ThreeBody
