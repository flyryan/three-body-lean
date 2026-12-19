module

public import Axis.Center

@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}


omit [Roots F] in
theorem cancel_both (f : Label→Label→V F) (a : ∀ i j,f i j= -f j i) :
    ∑ i, ∑ j, f i j=0 := by
  have e : ∑ i,∑ j,f i j= -(∑ i,∑ j,f i j) := by
    conv_rhs => rw [sum_comm]
    simp only [←sum_neg_distrib]
    exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => a i j)
  apply (smul_eq_zero.mp (show (2:F) • (∑ i,∑ j,f i j)=0 from ?_)).resolve_left two_ne_zero
  rw [two_smul]
  exact eq_neg_iff_add_eq_zero.mp e

theorem zero_sum (m : Label→F) (q : Row Label F) : ∑ i,m i • force m q i=0 := by
  simp only [force,smul_sum,smul_smul]
  apply cancel_both
  intro i j
  rw [len_sub (q j) (q i),mul_left_comm,←smul_neg,neg_sub]

theorem zero_torque (m : Label→F) (q : Row Label F) : spin m q (force m q)=0 := by
  simp only [spin,force,map_sum,smul_sum,map_smul,smul_smul]
  apply cancel_both
  intro i j
  simp only [map_sub,cross_self,sub_zero]
  rw [len_sub (q j) (q i),mul_left_comm,←smul_neg,cross_anticomm]

theorem centered_flow (s : Flow D q m) : Flow D (centered m q) m := by
  refine ⟨s.pos,s.fixed,?_,?_⟩
  · intro i j a
    rw [← sub_ne_zero,center_diff]
    exact sub_ne_zero.mpr (s.apart i j a)
  intro i
  rw [diff_center s.fixed,diff_center s.fixed]
  have h : meanPos m (force m q)=0 := by rw [meanPos,zero_sum,smul_zero]
  have e : force m (centered m q) i = force m q i := by simp only [force,center_diff]
  simp only [s.newton,e]
  rw [centered,h,sub_zero]

theorem fixed_spin (s : Flow D q m) :
    diffV D (spin m q (fun i => diffV D (q i))) = 0 := by
  simp only [spin,diff_sum,diffV_mul,fun i => (still_iff _).mp (s.fixed i),
    zero_smul,add_zero,diffCross,cross_self,zero_add,s.newton]
  exact zero_torque m q
end Axis
