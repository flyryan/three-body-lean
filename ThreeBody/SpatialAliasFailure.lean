module

public import ThreeBody.SpatialRaySharp

/-! # Turning failure of the polynomial bound into two admissible mass splits -/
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
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

structure Failure (q v l : ℝ) : Prop where
  positive : 0 < q
  left : 0 < v
  right : v < 1
  level : q*(1-v^3)=l
  small : 3 < l
  strict : 27*(1+l) < v^2*gain l

lemma failed (hq : 0 < q) (hh : ¬Safe q) : ∃ v l, Failure q v l := by
  unfold Safe at hh
  push Not at hh
  obtain ⟨v,hv,h₁,he⟩ := hh
  let l := q*(1-v^3)
  have hg : 27*(1+l) < v^2*gain l := sub_neg.mp he
  have hl : 0 ≤ l := mul_nonneg hq.le (sub_nonneg.mpr (pow_le_one₀ hv h₁))
  have hw := hg.trans_le (mul_le_of_le_one_left (gain_nonneg hl) (pow_le_one₀ hv h₁))
  have ht : 3 < l := by
    rw [Axial.expansion] at hw
    by_contra! hb
    have hs : l^2 ≤ 9 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hs hl,hw,hl]
  refine ⟨v,l,hq,hv.lt_of_ne ?_,h₁.lt_of_ne ?_,rfl,ht,hg⟩
  · rintro rfl
    norm_num at hg
    linarith
  rintro rfl
  norm_num [l] at ht

namespace Failure
variable (counter : Failure q v l)
include counter

lemma pos : 0 < l := by linarith only [counter.small]

lemma increase : 27 < gain l := by
  have h := counter.strict.trans_le
    (mul_le_of_le_one_left (gain_nonneg counter.pos.le) (pow_le_one₀ counter.left.le counter.right.le))
  linarith only [h,counter.pos]

/-- The true split s=4bc/(b+c)^2 is chosen so that the loss of
imbalance on one side exactly compensates for the change of angle. -/
lemma splits : ∃ s, 0 < s ∧ s*(1+l)<v^2 ∧ s < 1 ∧
    27*(1+l)*(1-s)=(v^2-s*(1+l))*gain l := by
  have hv := pow_lt_one₀ counter.left.le counter.right (by decide : 2≠0)
  have ha : 0 < 1+l := by linarith only [counter.pos]
  have hb := sub_pos.mpr counter.increase
  let s := (v^2*gain l-27*(1+l))/((1+l)*(gain l-27))
  have hq : s*((1+l)*(gain l-27))=v^2*gain l-27*(1+l) :=
    div_mul_cancel₀ _ (mul_pos ha hb).ne'
  have hl : s*(1+l)<v^2 := by
    apply lt_of_mul_lt_mul_right _ hb.le
    linarith only [hq,hv,counter.pos]
  have hp : 0 < s := div_pos (sub_pos.mpr counter.strict) (mul_pos ha hb)
  exact ⟨s,hp,hl,by nlinarith only [mul_pos hp counter.pos,hl,hv],by linarith only [hq]⟩

end Failure

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
