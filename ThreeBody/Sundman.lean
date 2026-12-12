module

public import ThreeBody.TotalApproach

/-! # Necessary conditions on physical initial velocities for any such total collision -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Sundman
namespace Total
variable (H : Total M T q v)
include H

theorem scalar :
    ∃ W : ℝ → ℝ, W 0 = M.relative (q 0) (v 0) ∧
      Approach T (M.energyOf (q 0) (v 0)) (fun t => ordinary (q t))
        (fun t => M.spread (q t)) W (fun t => M.spread (v t)) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨r,hc,hr⟩ := H.radial
  let e := M.energyOf (q 0) (v 0)
  have hstart : r 0 = M.relative (q 0) (v 0) := hr 0 (left_mem_Ico.mpr H.time) H.start
  refine ⟨fun s => r s - e*s,by simpa using hstart,
    H.time,H.pieces,?_,H.earlier,?_,hc.sub (continuousOn_const.mul continuousOn_id),?_,?_,?_⟩
  · have hs : Continuous (M.spread (E := E)) := by unfold Masses.spread Masses.relative; fun_prop
    exact hs.comp_continuousOn H.positions
  · simp [Masses.spread,Masses.relative,H.finish.1,H.finish.2]
  · intro t _ _
    rw [M.spread_eq h]
    positivity
  · intro t ht hg
    have hd := M.spread_deriv (H.speed t ht hg)
    have hr' : r t = M.relative (q t) (v t) := hr _ (Ioo_subset_Ico_self ht) hg
    convert! hd using 1
    rw [hr',Masses.inward]
    unfold e
    ring
  intro t ht hg
  let P := massColumns F q v
  have he : P.h F.frame t = e := by
    have h' := H.conservation (Ioo_subset_Ico_self ht) hg
    rw [M.energy_eq h] at h'
    exact h'
  have hv : HasDerivAt r (Dynamics.rate F.frame 0 1 P t) t := by
    apply (H.equations h ht hg).radial.congr_of_eventuallyEq
    filter_upwards [H.same_near hr ht hg] with s hs
    exact hs.trans (M.relative_eq h _ _)
  convert! hv.sub ((hasDerivAt_id' t).const_mul e) using 1
  have hn : F.frame.Regular (P.x t) (P.y t) := regular_columns F hg
  have hk : M.spread (v t) = P.energy2 t := M.spread_eq h _
  rw [Dynamics.rate,F.frame.matrix_zero,F.frame.force_self hn,hk]
  unfold Path.h at he
  linarith only [he]

theorem zero_angular (u z : E) : M.angular (q 0) (v 0) u z = 0 := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨W,_,A⟩ := H.scalar
  apply A.obstruction (show 0 < 1+8*‖u‖^2*‖z‖^2 by positivity)
  intro t ht hg
  rw [←H.momentum (Ioo_subset_Ico_self ht) hg u z, Masses.angular_eq h q v,
    M.spread_eq h,M.spread_eq h]
  exact spin_bound (massColumns F q v) u z t

/-- A necessary inequality involving only the initial state and the
candidate duration. No assumption about the sign of the energy. -/
theorem deadline :
    M.spread (q 0) - 2*M.inward (q 0) (v 0)*T + M.energyOf (q 0) (v 0)*T^2 ≤ 0 := by
  obtain ⟨W,he,A⟩ := H.scalar
  have hi := A.quadratic (left_mem_Ico.mpr H.time)
  rw [he] at hi
  unfold Masses.inward
  linarith only [hi]

theorem inward_start (he : 0 ≤ M.energyOf (q 0) (v 0)) :
    0 < M.inward (q 0) (v 0) := by
  by_contra! hn
  have hh := H.earlier 0 (left_mem_Ico.mpr H.time)
  linarith only [H.deadline,hh,mul_nonpos_of_nonpos_of_nonneg hn H.time.le,
    mul_nonneg he (sq_nonneg T)]

end Total

/-- A launch through any number of earlier lineups and admissible
binary continuations, ending in a first total collision. -/
def EventuallyCollides (M : Masses) (Q V : Bodies E) :=
  ∃ T, ∃ q v, Total M T q v ∧ q 0 = Q ∧ v 0 = V

theorem exclude_spin {u z : E} (h : M.angular Q V u z ≠ 0) :
    ¬EventuallyCollides M Q V := by
  rintro ⟨T,q,v,H,rfl,rfl⟩
  exact h (H.zero_angular u z)

theorem exclude_outward (he : 0 ≤ M.energyOf Q V) (hd : M.inward Q V ≤ 0) :
    ¬EventuallyCollides M Q V := by
  rintro ⟨T,q,v,H,rfl,rfl⟩
  exact hd.not_gt (H.inward_start he)

end Sundman

end ThreeBody
