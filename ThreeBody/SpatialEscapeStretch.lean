module

public import ThreeBody.SpatialEscapeFlip

/-! # The largest field occurs at the greatest allowed separation -/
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

/-- Derivative with respect to the inner separation at fixed outer radius. -/
def stretch (a b R r : ℝ) :=
  a*b*(1/(R-b*r)^2 - 1/(R+a*r)^2)

lemma work_stretch (hn : 0 < R-b*r) (hf : 0 < R+a*r) :
    HasDerivAt (work a b R) (stretch a b R r) r := by
  have hu := (hasDerivAt_const r a).div (((hasDerivAt_id' r).const_mul b).const_sub R) hn.ne'
  have hv := (hasDerivAt_const r b).div (((hasDerivAt_id' r).const_mul a).const_add R) hf.ne'
  convert! hu.add hv using 1
  unfold stretch
  ring

lemma field_stretch (hn : 0 < R-b*r) (hf : 0 < R+a*r) :
    HasDerivAt (field a b R) (2*a*b*(1/(R-b*r)^3 - 1/(R+a*r)^3)) r := by
  have hu := (hasDerivAt_const r a).div
    ((((hasDerivAt_id' r).const_mul b).const_sub R).pow 2) (pow_ne_zero 2 hn.ne')
  have hv := (hasDerivAt_const r b).div
    ((((hasDerivAt_id' r).const_mul a).const_add R).pow 2) (pow_ne_zero 2 hf.ne')
  convert! hu.add hv using 1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

lemma reaches (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hi : r ≤ L) (hn : b*L < R) :
    work a b R r ≤ work a b R L ∧ field a b R r ≤ field a b R L := by
  have aux (s : ℝ) (hs : s ∈ Icc r L) :=
    point_pos ha hb (hr.trans hs.1) ((mul_le_mul_of_nonneg_left hs.2 hb.le).trans_lt hn)
  constructor
  · apply increase (p₀:=work a b R) hi
    intro s hs
    obtain ⟨h₁,h₂,h₃⟩ := aux s hs
    exact ⟨_,work_stretch h₁ h₂,mul_nonneg (mul_pos ha hb).le
      (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos h₁ 2)
        (pow_le_pow_left₀ h₁.le h₃ 2)))⟩
  apply increase (p₀:=field a b R) hi
  intro s hs
  obtain ⟨h₁,h₂,h₃⟩ := aux s hs
  exact ⟨_,field_stretch h₁ h₂,mul_nonneg (by positivity)
    (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos h₁ 3)
      (pow_le_pow_left₀ h₁.le h₃ 3)))⟩

lemma work_rate (hn : 0 < R-b*r) (hf : 0 < R+a*r) :
    HasDerivAt (fun t => work a b t r) (-field a b R r) R := by
  convert! ((hasDerivAt_const R a).div
    ((hasDerivAt_id' R).sub_const (b*r)) hn.ne').add
    ((hasDerivAt_const R b).div ((hasDerivAt_id' R).add_const (a*r)) hf.ne') using 1
  unfold field
  ring

end Tidal.Endpoint

end ThreeBody.Space
