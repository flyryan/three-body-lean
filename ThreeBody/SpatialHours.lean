module

public import ThreeBody.SpatialProtection
public import ThreeBody.SpaceMeterLong

/-! # A bound on auxiliary time before reading the trajectory -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

def reach (M : Masses) (e T b : ℝ) :=
  max (Meter.radius M e b) (2*T/(Meter.gain M b * Meter.radius M e b ^ 2))

lemma read_zero (H : Run M e z) : stamp (globe M e z 0) = 0 := by
  rw [H.globe_zero,stamp_packed]

theorem length_bound (H : Run M e z) (hb : 0 < b)
    (h : ∀ u, |stamp (globe M e z u)| ≤ T → b ≤ barrier (globe M e z u))
    (ht : |stamp (globe M e z s)| ≤ T) : |s| ≤ reach M e T b := by
  let f := fun u => stamp (globe M e z u)
  have hm : Monotone f := H.globe_strict.monotone
  have hz : f 0 = 0 := read_zero H
  have hn := (abs_nonneg _).trans ht
  have hl : -T ≤ f s := (abs_le.mp ht).1
  have hr : f s ≤ T := (abs_le.mp ht).2
  rcases le_total 0 s with hs|hs
  · rw [abs_of_nonneg hs]
    apply Meter.span_le H hb (s := 0)
    · rw [zero_add]
      intro u hu
      apply h
      exact abs_le.mpr ⟨(neg_nonpos.mpr hn).trans (hz.ge.trans (hm hu.1)),(hm hu.2).trans hr⟩
    rw [zero_add,read_zero H,sub_zero]
    exact hr
  rw [abs_of_nonpos hs]
  apply Meter.span_le H hb (s := s)
  · rw [add_neg_cancel]
    intro u hu
    apply h
    exact abs_le.mpr ⟨hl.trans (hm hu.1),(hm hu.2).trans (hz.le.trans hn)⟩
  rw [add_neg_cancel,read_zero H,zero_sub]
  exact neg_le.mp hl

/-- Sufficient information about the unknown time in the polynomial system.
This also makes sense for data with no angular momentum. -/
structure Controlled (M : Masses) (e : ℝ) (z : ℝ → Phase) (T b L : ℝ) : Prop where
  positive : 0 < b
  target : ∃ s : ℝ, stamp (globe M e z s) = T ∧ |s| ≤ L ∧
    b ≤ (globe M e z s).2.2 ∧ b ≤ barrier (globe M e z s)

theorem ahead (H : Run M e z) (h : angular (z 0) x y ≠ 0) (T : ℝ) :
    let b := envelope M e |T| (spinFloor (z 0) x y) (z 0)
    Controlled M e z T b (reach M e |T| b) := by
  have ht : T ∈ range (fun u => stamp (globe M e z u)) := by
    rw [H.globe_range,H.all_times h]
    exact mem_univ _
  obtain ⟨s,hs⟩ := ht
  have h₁ : |stamp (globe M e z s)| ≤ |T| := (congrArg abs hs).le
  obtain ⟨hb,_,ha⟩ := protection H (reserve_pos h x y) (x := x) (y := y) rfl |T|
  exact ⟨hb,s,hs,length_bound H hb (fun u hu => (ha u hu).2) h₁,ha s h₁⟩

end Horizon

end ThreeBody.Space
