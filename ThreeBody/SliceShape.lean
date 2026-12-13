module

public import ThreeBody.SliceMotion

/-! # Restoring the energy scale after stopping the fall -/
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
variable (hh : 0 < h) (I : ℝ)

def shape (X : active M h I E) : Domain E M h :=
  ⟨normalize M h (P.atLevel hh I X.val),normalized hh ((P.genuine_level hh).mpr X.property)⟩

theorem shape_cont : Continuous (P.shape hh I) := by
  have hp : Continuous (fun X : active M h I E => P.atLevel hh I X.val) :=
    (P.level_cont hh I).comp continuous_subtype_val
  have h₀ : Continuous (fun X : active M h I E => Hill.potential M (P.atLevel hh I X.val)) :=
    continuous_iff_continuousAt.mpr fun X =>
      (potential_cont M (((P.genuine_level hh).mpr X.property).ordinary M)).comp
        (f := fun X : active M h I E => P.atLevel hh I X.val) hp.continuousAt
  exact ((h₀.div_const h).smul hp).subtype_mk _

lemma shape_val (X : active M h I E) : (P.shape hh I X).val =
    normalize M h (P.atLevel hh I X.val) := rfl

lemma shape_still (X : active M h I E) (hs : inertia M X.val.val ≤ I) : P.shape hh I X = X.val := by
  apply Subtype.ext
  rw [P.shape_val,P.start_case hh hs,normalize_fixed _ hh]

theorem shape_moving (X : active M h I E) (hs : I < inertia M X.val.val) :
    I < inertia M (P.shape hh I X).val ∧
    toLevel M I (P.shape hh I X).val = P.atLevel hh I X.val := by
  have hg := ((P.genuine_level hh).mpr X.property).ordinary M
  obtain ⟨_,hi,hb⟩ := P.positive_hit hh X.property hs
  rw [P.shape_val]
  have hr := restore M hh hg
  rw [hi] at hr
  refine ⟨lt_of_eq_of_lt hi.symm ?_,hr⟩
  rw [normalize,scaled_inertia]
  exact lt_mul_of_one_lt_left (inertia_pos M hg)
    (one_lt_pow₀ ((one_lt_div hh).mpr hb) (by norm_num))

lemma shape_iff (X : active M h I E) :
    I < inertia M (P.shape hh I X).val ↔ I < inertia M X.val.val := by
  refine ⟨fun h' => ?_,fun hs => (P.shape_moving hh I X hs).1⟩
  by_contra! hw
  rw [P.shape_still hh I X hw] at h'
  exact h'.not_ge hw

theorem shape_injective : Function.Injective (P.shape hh I) := by
  intro X Y he
  by_cases hs : I < inertia M X.val.val
  · have h₁ := (P.shape_iff hh I X).mpr hs
    rw [he] at h₁
    have hy := (P.shape_iff hh I Y).mp h₁
    have hx := (P.shape_moving hh I X hs).2
    rw [he,(P.shape_moving hh I Y hy).2] at hx
    have hw := P.segment hh Y.property hy
    rw [hx] at hw
    exact Subtype.ext ((P.segment hh X.property hs).unique hw).1
  have hn := mt (P.shape_iff hh I X).mp hs
  rw [he] at hn
  have hy := mt (P.shape_iff hh I Y).mpr hn
  rw [P.shape_still hh I X (le_of_not_gt hs),P.shape_still hh I Y (le_of_not_gt hy)] at he
  exact Subtype.ext he

end Family

end Slice

end ThreeBody.Release
