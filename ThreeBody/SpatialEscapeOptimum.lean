module

public import ThreeBody.SpatialEscapeCritical

/-! # The minimizing length for every energy sign -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)

/-- The positive length that minimizes the speed required by this family
of tests. Its definition does not involve the speed or inner size. -/
def optimal (M : Masses) (e R : ℝ) :=
  if e < 0 then min (critical M R) (pairProduct M / (-e)) else critical M R

lemma choice (M : Masses) (e : ℝ) (hr : 0 < R) :
    let D := optimal M e R
    0 < D ∧ D ≤ critical M R ∧ 0 ≤ e + pairProduct M/D ∧
      (D = critical M R ∨ e + pairProduct M/D = 0) := by
  have hk := (critical_spec M hr).1
  by_cases he : e < 0
  · have hb := div_pos (pair_pos M) (neg_pos.mpr he)
    have hi : e + pairProduct M/(pairProduct M/(-e)) = 0 := by
      rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ (pair_pos M).ne',add_neg_cancel]
    simp only [optimal,ite_eq_left he]
    refine ⟨lt_min hk hb,min_le_left _ _,?_,?_⟩
    · rw [←hi]
      exact add_le_add_right (div_le_div_of_nonneg_left (pair_pos M).le
        (lt_min hk hb) (min_le_right _ _)) e
    rcases le_total (critical M R) (pairProduct M/(-e)) with hl|hl
    · exact Or.inl (min_eq_left hl)
    exact Or.inr (by rw [min_eq_right hl,hi])
  simp only [optimal,ite_eq_right he]
  exact ⟨hk,le_rfl,add_nonneg (le_of_not_gt he) (div_pos (pair_pos M) hk).le,Or.inl trivial⟩

lemma admissible (M : Masses) (e : ℝ) (hr : 0 < R) :
    0 < optimal M e R ∧ heavy M * optimal M e R < R := by
  obtain ⟨hp,hk,_⟩ := choice M e hr
  exact ⟨hp,(mul_le_mul_of_nonneg_left hk (heavy_pos M).le).trans_lt
    (critical_spec M hr).2.1⟩

lemma right_branch (hr : 0 < R) (ha : optimal M e R ≤ l) (hb : l ≤ L)
    (hn : heavy M*L < R) : threshold M e R l ≤ threshold M e R L := by
  obtain ⟨hp,hk,_,h⟩ := choice M e hr
  have hl := hp.trans_le ha
  have hv := cheaper hl.le hb hn
  obtain ⟨hx,hy⟩ := threshold_lower M e R L
  rcases le_total (e + pairProduct M/l) 0 with h₁|h₁
  · rw [threshold_work h₁]
    exact hv.trans hx
  rw [threshold_cost h₁]
  rcases h with hs|hs
  · rw [hs] at ha
    exact (add_le_add_left (ascends hr ha hb hn) e).trans hy
  have hh : e + pairProduct M/l ≤ 0 :=
    (add_le_add_right (div_le_div_of_nonneg_left (pair_pos M).le hp ha) e).trans hs.le
  apply le_trans _ (hv.trans hx)
  unfold cost
  linarith only [hh]

theorem minimizes (hr : 0 < R) (hl : 0 < L) (hn : heavy M*L < R) (e : ℝ) :
    threshold M e R (optimal M e R) ≤ threshold M e R L := by
  obtain ⟨_,hk,hp,_⟩ := choice M e hr
  rcases le_total L (optimal M e R) with h|h
  · rw [threshold_cost hp]
    exact (add_le_add_left (descends hr hl h hk) e).trans (threshold_lower _ _ _ _).2
  exact right_branch hr le_rfl h hn

end Tidal.Endpoint

end ThreeBody.Space
