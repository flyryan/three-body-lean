module

public import ThreeBody.SpatialEscapePolynomial

/-! # The energy cost falls and then rises at a unique scale -/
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

noncomputable def fraction (M : Masses) := (root_exists M).choose

lemma fraction_spec (M : Masses) :
    0 < fraction M ∧ heavy M*fraction M < 1 ∧ marginal M 1 (fraction M) = pairProduct M := by
  obtain ⟨h,h',he⟩ := (root_exists M).choose_spec
  exact ⟨h,h',(root_iff h h').mp he⟩

def critical (M : Masses) (R : ℝ) := fraction M * R

lemma critical_spec (M : Masses) (hr : 0 < R) :
    0 < critical M R ∧ heavy M*critical M R < R ∧ marginal M R (critical M R) = pairProduct M := by
  obtain ⟨ha,hb,hc⟩ := fraction_spec M
  refine ⟨mul_pos ha hr,?_,(marginal_scale hr M _).trans hc⟩
  rw [critical,←mul_assoc]
  exact mul_lt_of_lt_one_left hr hb

lemma descends (hr : 0 < R) (hl : 0 < l) (hh : l ≤ L) (hx : L ≤ critical M R) :
    cost M R L ≤ cost M R l := by
  obtain ⟨_,hn,he⟩ := critical_spec M hr
  apply neg_le_neg_iff.mp
  apply increase (p₀:=fun x => -cost M R x) hh
  intro u hu
  have ha := hl.trans_le hu.1
  have hb := hu.2.trans hx
  have hc := (mul_le_mul_of_nonneg_left hb (heavy_pos M).le).trans_lt hn
  refine ⟨_,(cost_rate ha hc).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ?_) (sq_nonneg _))⟩
  rw [←he]
  rcases hb.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (marginal_lt ha ht hn).le

lemma ascends (hr : 0 < R) (hx : critical M R ≤ l) (hh : l ≤ L) (hn : heavy M*L < R) :
    cost M R l ≤ cost M R L := by
  obtain ⟨hk,_,he⟩ := critical_spec M hr
  apply increase (p₀:=cost M R) hh
  intro u hu
  have h := hx.trans hu.1
  have ha := hk.trans_le h
  have hc := (mul_le_mul_of_nonneg_left hu.2 (heavy_pos M).le).trans_lt hn
  refine ⟨_,cost_rate ha hc,div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)⟩
  rw [←he]
  rcases h.eq_or_lt with rfl|ht
  · exact le_rfl
  exact (marginal_lt hk ht hc).le

end Tidal.Endpoint

end ThreeBody.Space
