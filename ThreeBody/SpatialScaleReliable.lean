module

public import ThreeBody.SpatialScaleMargin

/-! # A rational observation window with a guaranteed noise tolerance -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

variable {ι : Type*} [Finite ι]

/-- All false matches over a common compact interval form a finite set.
The set includes all pairs in the catalogue. -/
theorem finite_errors (T : ι → Entry) {A : Set ℝ} (ha : IsCompact A)
    (hd : ∀ i, A ⊆ (T i).domain) :
    (⋃ i, ⋃ j, (A ∩ (T i).falseDates (T j))).Finite :=
  finite_iUnion fun i => finite_iUnion fun j =>
    (T i).finite (T j) ha (subset_inter (hd i) (hd j))

/-- Each nondegenerate common closed interval contains a rational
measurement time. The two positive tolerances can also be rational.
Neither the times nor the margins here are computed. -/
theorem reliable_reading (T : ι → Entry) (hab : a < b) (hd : ∀ i, Icc a b ⊆ (T i).domain) :
    ∃ q δ ε : ℚ, a < q ∧ (q:ℝ) < b ∧ 0 < δ ∧ 0 < ε ∧
      (∀ u : ℝ, |u-q| < δ → u ∈ Ioo a b) ∧ Reliable T q δ ε := by
  have hf := finite_errors T isCompact_Icc hd
  obtain ⟨q,hq,hf'⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_Ioo.sdiff hf.isClosed)
    (by
      by_contra hn
      apply Ioo_infinite hab
      exact hf.subset (fun u hu => by by_contra hc; exact hn ⟨u,hu,hc⟩))
  have hm : (q:ℝ) ∈ Icc a b := Ioo_subset_Icc_self hq
  obtain ⟨ε,hε,he⟩ := room T (t:=(q:ℝ)) (by
    intro i j h
    by_contra hn
    exact hf' (mem_iUnion.mpr ⟨i,mem_iUnion.mpr
      ⟨j,hm,⟨hd i hm,hd j hm⟩,h,hn⟩⟩))
  obtain ⟨δ,hδ,hr⟩ := margin T (fun i => hd i hm) he
  have hl : 0 < (δ:ℝ) := by exact_mod_cast hδ
  obtain ⟨r,hp,hs⟩ := exists_rat_btwn (lt_min hl
    (lt_min (sub_pos.mpr hq.1) (sub_pos.mpr hq.2)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨q,r,ε,hq.1,hq.2,by exact_mod_cast hp,hε,?_,?_⟩
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := abs_lt.mp hu
    constructor <;> linarith
  exact fun i j u v z hu hv => hr i j u v z (hu.trans h₁) (hv.trans h₁)

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
