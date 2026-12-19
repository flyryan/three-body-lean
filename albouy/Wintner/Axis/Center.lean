module

public import Four.Equations

/-! The center and intrinsic angular momentum on four labels. -/
@[expose] public section
noncomputable section
namespace Axis
open Four Tilt Finset
open scoped Matrix
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
    {D : Derivation ℤ F F} {m b z : Label→F} {q v : Row Label F}
    {i j k l : Label} {L u : V F}


def meanPos (m : Label → F) (q : Row Label F) :=
  (∑ i,m i)⁻¹ • ∑ i,m i • q i

def centered (m : Label → F) (q : Row Label F) :=
  fun i => q i - meanPos m q

def spin (m : Label → F) (q v : Row Label F) :=
  ∑ i,m i • (q i ⨯₃ v i)

def angular (m : Label → F) (q v : Row Label F) :=
  spin m (centered m q) (centered m v)

omit [LinearOrder F] [IsStrictOrderedRing F] [Roots F] in
theorem center_diff (m : Label → F) (q : Row Label F) (i j : Label) :
    centered m q i-centered m q j = q i-q j := sub_sub_sub_cancel_right _ _ _

omit [Roots F] in
theorem bary (M : ∀ n, 0<m n) (q : Row Label F) : ∑ i,m i • centered m q i=0 := by
  have h : 0< ∑ i,m i := sum_pos (fun i _ => M i) univ_nonempty
  simp only [centered,smul_sub,sum_sub_distrib,←sum_smul,meanPos,smul_smul,←sum_mul,
    mul_inv_cancel₀ h.ne',one_smul,sub_self]

omit [LinearOrder F] [IsStrictOrderedRing F] [Roots F] in
theorem diff_center (M : ∀ n, m n∈still D) (q : Row Label F) (i : Label) :
    diffV D (centered m q i) = centered m (fun i => diffV D (q i)) i := by
  have h : (∑ i,m i)⁻¹∈still D := (still D).inv_mem (sum_mem fun i _ => M i)
  simp only [centered,meanPos,diffV_sub,diffV_mul,diff_sum,(still_iff _).mp h,
    fun i => (still_iff _).mp (M i),zero_smul,add_zero]

end Axis
