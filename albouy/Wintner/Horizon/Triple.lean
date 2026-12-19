module

public import Horizon.Leading

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

section
variable {R : Type} [CommRing R] (x y z w : V R) (r : R)

lemma cycle : tri x y z = tri y z x := triple_product_permutation _ _ _
lemma anti : tri x y z= - tri x z y := by rw [tri,tri,←cross_anticomm z y,dotProduct_neg]
lemma anti1 : tri x y z= - tri y x z := by rw [cycle,anti y]
@[simp] lemma diag1 : tri x x y=0 := dot_self_cross x y
@[simp] lemma diag2 : tri x y x=0 := dot_cross_self y x
@[simp] lemma diag3 : tri x y y=0 := by simp [tri]
@[simp] lemma tri_zero : tri 0 y z=0 := by simp [tri]

lemma tri_add₁ : tri (x+w) y z=tri x y z + tri w y z := add_dotProduct _ _ _
lemma tri_add₂ : tri x (y+w) z=tri x y z + tri x w z := by
  rw [cycle,tri_add₁,←cycle x y,←cycle x w]
lemma tri_add₃ : tri x y (z+w)=tri x y z + tri x y w := by
  rw [cycle,tri_add₂,←cycle x y,←cycle x y]

lemma tri_sub₁ : tri (x-w) y z=tri x y z - tri w y z := sub_dotProduct _ _ _
lemma tri_sub₂ : tri x (y-w) z=tri x y z - tri x w z := by
  rw [cycle,tri_sub₁,←cycle x y,←cycle x w]
lemma tri_sub₃ : tri x y (z-w)=tri x y z - tri x y w := by
  rw [cycle,tri_sub₂,←cycle x y,←cycle x y]

lemma tri_mul₁ : tri (r • x) y z=r*tri x y z := smul_dotProduct _ _ _
lemma tri_mul₂ : tri x (r • y) z=r*tri x y z := by
  rw [cycle,tri_mul₁,←cycle x y]
lemma tri_mul₃ : tri x y (r • z)=r*tri x y z := by
  rw [cycle,tri_mul₂,←cycle x y]

end

lemma ribbon_eq (x y a b z : V ℝ) :
    tri (ribbon x a) (ribbon y b) (constV z)=
      pc (tri x y z)-px*(pc (tri a y z+tri x b z)-px*pc (tri a b z)) := by
  simp only [ribbon,tri_sub₁,tri_sub₂,tri_mul₁,tri_mul₂,const_tri,map_add]
  ring

lemma strip {p : ps} {x : ℝ} (h : pc x - px*p=0) : x=0 ∧ p=0 := by
  have k : x=0 := by simpa using congrArg PowerSeries.constantCoeff h
  rw [k,map_zero,zero_sub,neg_eq_zero] at h
  exact ⟨k,PowerSeries.X_mul_inj.mp (h.trans (mul_zero _).symm)⟩

lemma ribbon_zero {x y a b z : V ℝ}
    (h : tri (ribbon x a) (ribbon y b) (constV z)=0) :
    tri x y z=0 ∧ tri a y z+tri x b z=0 ∧ tri a b z=0 := by
  rw [ribbon_eq] at h
  obtain ⟨e,g⟩ := strip h
  obtain ⟨d,k⟩ := strip g
  exact ⟨e,d,PowerSeries.C_injective (k.trans (map_zero _).symm)⟩

end Horizon
