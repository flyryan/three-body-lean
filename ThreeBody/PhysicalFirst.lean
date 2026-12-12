module

public import ThreeBody.MovingCenter

/-! # Extension of the physical positions and velocities up to first alignment -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

open Shapes
namespace Uniform
variable {U : Units} {T S t : ℝ} {q v : ℝ → Bodies E}

omit [InnerProductSpace ℝ E] in
lemma agree_closed {R : ℝ → Bodies E} {S : ℝ} (hT : 0 < T) (hle : T ≤ S)
    (hc : ContinuousOn R (Icc 0 S)) (hq : ContinuousOn q (Icc 0 T))
    (he : EqOn R q (Ioo 0 T)) : EqOn R q (Icc 0 T) := by
  exact he.of_subset_closure (hc.mono (Icc_subset_Icc_right hle)) hq
    Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])

theorem Eject.first_reference (C : Conjecture50 E)
    (H : Eject reference T q v) (ht : t ∈ Ioo 0 T) (hn : ¬equilateral (q t)) :
    ∃ S Q V, T ≤ S ∧ Eject reference S Q V ∧ lineup (Q S) ∧
      EqOn Q q (Icc 0 T) ∧ EqOn V v (Ioo 0 T) := by
  have hne : (reduce q v).shape t ≠ pole := by
    rw [read_shape]
    exact fun h => hn ((pole_iff (sum_pos (H.rank _ ht))).mp h)
  obtain ⟨S,P,hle,hP,ha,_,_⟩ := C.finite H.motion H.free _ ht hne
  obtain ⟨c,b,hc,hb⟩ := H.uniform_center
  obtain ⟨J,hj⟩ := rebuild hP c b
  refine ⟨S,_,_,hle,J,hj,agree_closed H.time hle J.positions H.positions ?_,?_⟩
  · intro s hs
    apply reference.restore_eq basis
    · rw [built,reference.center_place,hc _ (Ioo_subset_Icc_self hs)]
    rw [project_built]
    exact congrArg Prod.fst (ha hs)
  intro s hs
  apply reference.restore_eq basis
  · rw [builtV,reference.center_place,hb _ hs]
  rw [project_builtV]
  exact congrArg Prod.snd (ha hs)

/-- The physical history can be continued to a first line. Its positions
are unchanged on the entire closed original segment and its velocity is
unchanged on the open segment, even with a moving center. -/
theorem Eject.first (C : Conjecture50 E) (H : Eject U.bodies T q v)
    (ht : t ∈ Ioo 0 T) (hn : ¬equilateral (q t)) :
    ∃ S Q V, T ≤ S ∧ Eject U.bodies S Q V ∧ lineup (Q S) ∧
      EqOn Q q (Icc 0 T) ∧ EqOn V v (Ioo 0 T) := by
  have hh := scale_inside U.rate_pos rfl ht
  have hne : ¬equilateral (standard U q (U.rate*t)) := by
    simpa only [standard,inv_mul_cancel_left₀ U.rate_pos.ne'] using hn
  obtain ⟨S,Q,V,hle,hQ,hL,hq,hv⟩ := H.normalize.first_reference C hh hne
  have hle' : T ≤ S/U.rate := (le_div_iff₀ U.rate_pos).mpr ((mul_comm T _).le.trans hle)
  refine ⟨_,_,_,hle',hQ.denormalize U,?_,?_,?_⟩
  · simpa only [mul_div_cancel₀ _ U.rate_pos.ne'] using hL
  · intro s hs
    have hh' : Q (U.rate*s) = standard U q (U.rate*s) := hq (scale_interval U.rate_pos rfl hs)
    simpa only [standard,inv_mul_cancel_left₀ U.rate_pos.ne'] using hh'
  intro s hs
  have hh' : V (U.rate*s) = standardV U v (U.rate*s) := hv (scale_inside U.rate_pos rfl hs)
  simpa only [standardV,inv_mul_cancel_left₀ U.rate_pos.ne',smul_inv_smul₀ U.rate_pos.ne']
    using congrArg (U.rate • ·) hh'

end Uniform

end ThreeBody
