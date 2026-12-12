module

public import ThreeBody.PhysicalData
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Interpreting the initial measurements as one-sided physical derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {M : Masses} {F : Gaps} {T t : ℝ}

namespace Fall
variable {q v : ℝ → Bodies E} (H : Fall M T q v)
include H

theorem starting_velocity : HasDerivWithinAt q (v 0) (Ici 0) 0 := by
  have hh : Ioo 0 T ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT H.time
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (H.speed s hs).differentiableAt.differentiableWithinAt)
    ((H.positions 0 (left_mem_Icc.mpr H.time.le)).mono Ioo_subset_Icc_self) hh ?_
  apply H.velocities.congr'
  filter_upwards [hh] with s hs
  exact (H.speed _ hs).deriv.symm

theorem starting_dilation :
    HasDerivWithinAt (fun s => M.spread (q s)) (-2*M.inward (q 0) (v 0)) (Ici 0) 0 := by
  have hh : Ioo 0 T ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT H.time
  have hq := H.positions 0 (left_mem_Icc.mpr H.time.le)
  have hc : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun s hs => (M.spread_deriv (H.speed _ hs)).differentiableAt.differentiableWithinAt)
    (((hc.comp_continuousOn H.positions) 0 (left_mem_Icc.mpr H.time.le)).mono Ioo_subset_Icc_self) hh ?_
  have hq' : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) :=
    hq.mono_left (nhdsWithin_le_of_mem (mem_of_superset hh Ioo_subset_Icc_self))
  have hg : Continuous (fun p : Bodies E × Bodies E => -2*M.inward p.1 p.2) := by
    unfold Masses.inward Masses.relative
    fun_prop
  apply ((hg.tendsto _).comp (hq'.prodMk_nhds H.velocities)).congr'
  filter_upwards [hh] with s hs
  exact (M.spread_deriv (H.speed _ hs)).deriv.symm

end Fall

variable {Q V W : Bodies E} {b : E} {S : ℝ}

theorem Collapse.measure_unique (H : Collapse M Q b T V) (J : Collapse M Q b S W)
    (he : M.energyOf Q V = M.energyOf Q W) (hd : M.inward Q V = M.inward Q W) :
    T = S ∧ V = W := by
  obtain ⟨F,h⟩ := M.exists_euler
  simp only [M.energy_eq h,M.inward_eq h] at he hd
  obtain ⟨ht,hv⟩ := (H.project h).measure_unique (J.project h) hd.symm he.symm
  exact ⟨ht,M.restore_eq F (H.1.trans J.1.symm) hv.symm⟩

theorem Collapse.time_unique (H : Collapse M Q b T V) (J : Collapse M Q b S V) : T = S :=
  (H.measure_unique J rfl rfl).1

end ThreeBody
