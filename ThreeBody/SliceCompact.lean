module

public import ThreeBody.SliceOpen

/-! # Compactness of release data with bounded lengths and positive area -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

open Binary

def pool (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) (h a b : ℝ) := {X : Domain E M h | a ≤ areaSq X.val ∧ ‖X.val‖ ≤ b}

theorem pool_compact [ProperSpace E] (M : Masses) (h : ℝ) (ha : 0 < a) (b : ℝ) :
    IsCompact (pool E M h a b) := by
  let W := closedBall (0 : Bodies E) b ∩ {Q | a ≤ areaSq (distances Q)}
  have hc : IsCompact W := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (Binary.area_cont.comp distances_cont))
  have : CompactSpace W := isCompact_iff_compactSpace.mp hc
  have hr (Q : W) : triangle Q.val := (real_iff _).mp (ha.trans_le Q.property.2)
  let K := {Q : W | M.binding Q.val = h}
  have hm : Continuous (fun Q : W => M.binding Q.val) :=
    continuous_iff_continuousAt.mpr fun Q =>
      (binding_at M (hr Q)).comp continuous_subtype_val.continuousAt
  have hk : IsCompact K := (isClosed_eq hm continuous_const).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let f : K → Domain E M h := fun Q => ⟨distances Q.val.val,Q.val.val,hr _,Q.property,rfl⟩
  have hf : Continuous f := (distances_cont.comp (continuous_subtype_val.comp
    continuous_subtype_val)).subtype_mk _
  have he : pool E M h a b = (range f) ∩ {X | ‖X.val‖ ≤ b} := by
    ext X
    constructor
    · intro hx
      obtain ⟨Q,hq,_,_⟩ := X.property
      obtain ⟨A⟩ := axes_of_triangle hq
      obtain ⟨_,hb,hd⟩ := rank X A
      have hy : A.render X.val ∈ W := by
        refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
        · exact (norm_at_zero (show (A.render X.val).1 = 0 from rfl)).trans (by rw [hd];exact hx.2)
        change a ≤ areaSq (distances (A.render X.val))
        rw [hd]
        exact hx.1
      exact ⟨⟨⟨⟨_,hy⟩,hb⟩,Subtype.ext hd⟩,hx.2⟩
    rintro ⟨⟨Q,rfl⟩,hb⟩
    exact ⟨Q.val.property.2,hb⟩
  rw [he]
  exact (isCompact_range hf).inter_right (isClosed_le (val_cont M h).norm continuous_const)

namespace Family
variable [CompleteSpace E] (P : Family E M h)

theorem bounded_source (hh : 0 < h) (hs : a ≤ areaSq (P.atLevel hh I X))
    (hb : ‖P.atLevel hh I X‖ ≤ b) : X ∈ pool E M h a (diameterCap M h b) := by
  have ht := P.moment_mem hh I X
  constructor
  · by_contra! hf
    rw [← P.data X] at hf
    exact hs.not_gt (flat_at (P.path X).toContact ht hf)
  have hd := P.distance_cost hh (left_mem_Icc.mpr (P.positive_time X).le) ht
  rw [P.data,sub_zero,abs_of_nonneg ht.1,dist_comm] at hd
  have hi := le_sqrt_of_sq_le (hd.trans
    (mul_le_mul_of_nonneg_right (ht.2.trans (P.cap X).le) (lengthCost_pos M hh).le))
  rw [← P.level_eq] at hi
  rw [dist_eq_norm] at hi
  have hz := (abs_le.mp ((abs_norm_sub_norm_le X.val _).trans hi)).2
  unfold diameterCap
  linarith only [hz,hb]

end Family

end Slice

end ThreeBody.Release
