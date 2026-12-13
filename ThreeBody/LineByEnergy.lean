module

public import ThreeBody.TimeComparison

/-! # From a time estimate to the existence of an alignment before the stated time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Sundman

/-- A classical Newtonian solution followed for this long has a lineup
strictly before the stated bound. All data for the bound are initial. -/
theorem line_by_energy {h : ℝ} (hh : 0 < h)
    (he : M.energyOf (q 0) (v 0) = -h) (hs : NoSpin M (q 0) (v 0))
    (hv : ∀ t ∈ Ico 0 (spanBound M h), HasDerivAt q (v t) t)
    (ha : ∀ t ∈ Ico 0 (spanBound M h), HasDerivAt v (M.accel (q t)) t) :
    ∃ t ∈ Ico 0 (spanBound M h), lineup (q t) := by
  by_contra! hx
  have ht : 0 < spanBound M h := by
    rw [span_double]
    exact mul_pos (by norm_num) (timeBound_pos M hh)
  have H : Stretch M (spanBound M h) q v :=
    ⟨ht,fun t hu => not_not.mp (mt (line_iff _).mpr (hx t hu)),hv,ha⟩
  exact lt_irrefl _ (H.span_lt hs hh he)

theorem line_by_previous_bound {h : ℝ} (hh : 0 < h)
    (he : M.energyOf (q 0) (v 0) = -h) (hs : NoSpin M (q 0) (v 0))
    (hv : ∀ t ∈ Ico 0 (tsygvintsev M h), HasDerivAt q (v t) t)
    (ha : ∀ t ∈ Ico 0 (tsygvintsev M h), HasDerivAt v (M.accel (q t)) t) :
    ∃ t ∈ Ico 0 (spanBound M h), t < tsygvintsev M h ∧ lineup (q t) := by
  have hh' := span_le M hh
  have hi : Ico 0 (spanBound M h) ⊆ Ico 0 (tsygvintsev M h) := Ico_subset_Ico_right hh'
  obtain ⟨t,ht,hl⟩ := line_by_energy (q := q) (v := v) hh he hs
    (fun t hu => hv t (hi hu)) (fun t hu => ha t (hi hu))
  exact ⟨t,ht,(hi ht).2,hl⟩

theorem first_contact_by_energy [CompleteSpace E] (M : Masses) (hq : triangle Q) :
    ∃ (t : ℝ) (q v : ℝ → Bodies E), q 0 = Q ∧ FirstContact M t q v ∧
      t < timeBound M (M.binding Q) ∧ timeBound M (M.binding Q) ≤ tsygvintsev M (M.binding Q)/2 := by
  obtain ⟨p,w,he,H⟩ := first_contact M hq
  exact ⟨_,p,w,he,H,first_time_lt M hq,drop_half M (binding_pos M (ordinary_triangle M hq))⟩

end ThreeBody.Release
