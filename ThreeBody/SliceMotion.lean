module

public import ThreeBody.SliceArrival

/-! # Every nontrivial selected record is a physical segment at the specified size -/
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

namespace Family
variable (P : Family E M h)

open Hill
variable [CompleteSpace E]

theorem positive_hit (hh : 0 < h) (hx : X ∈ active M h I E)
    (hs : I < inertia M X.val) :
    P.moment hh I X ∈ Ioo 0 (P.T X) ∧
    inertia M (P.atLevel hh I X) = I ∧
    h < Hill.potential M (P.atLevel hh I X) := by
  have hsize : inertia M (P.atLevel hh I X) = I := by
    rw [P.level_size,clip,P.end_size,P.start_size,min_eq_left hs.le]
    exact max_eq_right (le_of_lt hx)
  have he := P.moment_mem hh I X
  have ha : 0 < P.moment hh I X := by
    apply lt_of_le_of_ne he.1
    intro hz
    rw [P.level_eq,← hz,P.data] at hsize
    exact hs.ne hsize.symm
  have hb : P.moment hh I X < P.T X := by
    apply lt_of_le_of_ne he.2
    intro hz
    rw [P.level_eq,hz,P.at_end] at hsize
    exact (show inertia M (firstMap X) < I from hx).ne hsize
  refine ⟨⟨ha,hb⟩,hsize,?_⟩
  have ht := Spread.uniform_gain (P.path X).toContact hh (P.energy X) ⟨ha,hb⟩
  have hk := Sundman.kappa_pos M
  have hh' : h^2 < Hill.potential M (P.atLevel hh I X)^2 := by
    apply lt_of_lt_of_le _ ht
    exact lt_add_of_pos_right _ (by positivity)
  exact lt_of_pow_lt_pow_left₀ _ (potential_pos M
    (((P.genuine_level hh).mpr hx).ordinary M)).le hh'

structure SegmentTo (M : Masses) (h : ℝ) (X : Domain E M h) (s : Triple) (t : ℝ) : Prop where
  motion : ∃ q v : ℝ → Bodies E, Drop M t q v ∧ distances (q 0) = X.val ∧ distances (q t) = s

omit [CompleteSpace E] in
lemma data_binding (he : distances (q 0) = X.val) : M.binding (q 0) = h := by
  have hh := (real_data X).2
  rw [← he] at hh
  exact hh

theorem segment (hh : 0 < h) (hx : X ∈ active M h I E)
    (hs : I < inertia M X.val) :
    SegmentTo M h X (P.atLevel hh I X) (P.moment hh I X) :=
  ⟨_,_,(P.path X).truncate (P.positive_hit hh hx hs).1,P.data X,rfl⟩

omit [CompleteSpace E] in
theorem SegmentTo.unique (H : SegmentTo M h X s t) (G : SegmentTo M h Y s T) :
    X = Y ∧ t = T := by
  obtain ⟨q,v,A,h₀,h₁⟩ := H.motion
  obtain ⟨p,w,B,g₀,g₁⟩ := G.motion
  have hh : M.binding (q 0) = M.binding (p 0) := (data_binding h₀).trans (data_binding g₀).symm
  have hd := distances_eq.mp (h₁.trans g₁.symm)
  obtain ⟨he,hg⟩ := A.contact.inverse B.contact hd hh
  exact ⟨Subtype.ext (h₀.symm.trans ((distances_eq.mpr (hg 0 (left_mem_Icc.mpr A.time.le))).trans g₀)),he⟩

end Family

end Slice

end ThreeBody.Release
