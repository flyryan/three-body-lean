module

public import ThreeBody.SpatialDoubleSlopes

/-! # Three distinct ratios cannot produce the same second and fourth angular data -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double

lemma twice (ha : code M=code N) (hb : code N=code C)
    (hr : fraction M < fraction N) (hs : fraction N < fraction C)
    (hp : part M*other T (fraction M)=part N*other T (fraction N))
    (hq : part N*other T (fraction N)=part C*other T (fraction C))
    (ht : 0 < other T (fraction N)) : False := by
  have hl : fall M N*other T (fraction N)=part M*rise T M N := by
    apply mul_right_cancel₀ (sub_pos.mpr hr).ne'
    linear_combination -other T (fraction N)*fall_eq ha + part M*rise_eq T M N + hp
  have hu : fall N C*other T (fraction N)=part C*rise T N C := by
    apply mul_right_cancel₀ (sub_pos.mpr hs).ne'
    linear_combination -other T (fraction N)*fall_eq hb + part C*rise_eq T N C + hq
  have he := mul_lt_mul_of_pos_right (fall_lt ha hb hr hs) ht
  rw [hl,hu] at he
  exact he.not_ge (mul_le_mul (part_lt (ha.trans hb) (hr.trans hs)).le (rise_le hr hs T)
    (rise_pos T N C).le (part_pos M).le)

structure Match (M N : Masses) (a b : ℝ) : Prop where
  leading : signature M=signature N
  outer : marker M=marker N
  second : contrast M a=contrast N b
  fourth : Axial.factor M*Axial.fourth a=Axial.factor N*Axial.fourth b

namespace Match
variable (h : Match M N a b)
include h

lemma symm : Match N M b a :=
  ⟨h.leading.symm,h.outer.symm,h.second.symm,h.fourth.symm⟩

lemma trans (k : Match N C b c) : Match M C a c :=
  ⟨h.leading.trans k.leading,h.outer.trans k.outer,h.second.trans k.second,h.fourth.trans k.fourth⟩

lemma common : code M=code N := by rw [code,code,h.leading,h.outer]

lemma equal (ht : contrast M a=T) : part M*other T (fraction M)=part N*other T (fraction N) := by
  have hh := shared M a
  rw [h.fourth,←shared N b,h.common,h.second.symm.trans ht,ht] at hh
  exact mul_left_cancel₀ (code_pos N).ne' hh

lemma order (k : Match N C b c) (ha : ratioOf N < ratioOf M) (hb : ratioOf C < ratioOf N) :
    False := by
  apply twice h.common k.common (lower ha) (lower hb) (h.equal h.second) (k.equal rfl)
  rw [angular]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (pos N)
    (compare_fourth h.leading h.outer ha h.second h.fourth))

theorem either (k : Match M C a c) (hn : ratioOf M ≠ ratioOf N) :
    ratioOf C=ratioOf M ∨ ratioOf C=ratioOf N := by
  have j := h.symm.trans k
  rcases lt_or_gt_of_ne hn with h₁|h₁
  · rcases lt_trichotomy (ratioOf C) (ratioOf M) with h₂|he|h₂
    · exact (h.symm.order k h₁ h₂).elim
    · exact Or.inl he
    rcases lt_trichotomy (ratioOf C) (ratioOf N) with h₃|he|h₃
    · exact (j.order k.symm h₃ h₂).elim
    · exact Or.inr he
    exact (j.symm.order h.symm h₃ h₁).elim
  rcases lt_trichotomy (ratioOf C) (ratioOf N) with h₂|he|h₂
  · exact (h.order j h₁ h₂).elim
  · exact Or.inr he
  rcases lt_trichotomy (ratioOf C) (ratioOf M) with h₃|he|h₃
  · exact (k.order j.symm h₃ h₂).elim
  · exact Or.inl he
  exact (k.symm.order h h₃ h₁).elim

end Match
end Double

end ThreeBody.Space.Tidal.LongRange.Impact
