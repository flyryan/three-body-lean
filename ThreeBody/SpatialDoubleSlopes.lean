module

public import ThreeBody.SpatialDoubleProfile

/-! # Opposite changes of the two factors along the mass curve -/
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

def secant (x y : ℝ) := (x+y)/(x^2+x*y+y^2)

lemma compare (ha : b<a) (hb : c<b) (hc : 0 < c) : secant a b<secant b c := by
  have hp := hc.trans hb
  have hq := hp.trans ha
  apply lt_trans (b:=2/(3*b))
  · rw [secant,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos (sub_pos.mpr ha) (show 0 < 2*a+b by positivity)]
  rw [secant,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr hb) (show 0 < 2*c+b by positivity)]

def fall (M N : Masses) :=
  code M*(3+secant (Axial.weight M) (Axial.weight N))

def rise (T : ℝ) (M N : Masses) :=
  28+35*T^2/(fraction M*fraction N)

lemma rise_pos (T : ℝ) (M N : Masses) : 0 < rise T M N := by
  have ha := pos M
  have hb := pos N
  rw [rise]
  positivity

lemma fall_lt (ha : code M=code N) (hb : code N=code C)
    (hr : fraction M < fraction N) (hs : fraction N < fraction C) : fall M N < fall N C := by
  rw [fall,fall,ha]
  apply mul_lt_mul_of_pos_left _ (code_pos N)
  exact add_lt_add_right (compare (weight_lt ha hr) (weight_lt hb hs) (Axial.weight_pos C)) _

lemma rise_le (hr : fraction M < fraction N) (hs : fraction N < fraction C) (T : ℝ) :
    rise T N C ≤ rise T M N := by
  rw [rise,rise,mul_comm (fraction N) (fraction C)]
  apply add_le_add_right
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pos M) (pos N))
    (mul_le_mul_of_nonneg_right (hr.trans hs).le (pos N).le)

lemma fall_eq (hc : code M=code N) :
    part M-part N=fall M N*(fraction N-fraction M) := by
  have he : code M*(fraction N-fraction M)=Axial.weight M^3-Axial.weight N^3 := by
    rw [cube,cube,←hc]
    ring
  have hp := Axial.weight_pos M
  have hq := Axial.weight_pos N
  rw [part,part,←hc,fall,secant]
  field_simp
  linear_combination -(Axial.weight M+Axial.weight N)*he

lemma rise_eq (T : ℝ) (M N : Masses) :
    other T (fraction N)-other T (fraction M)=rise T M N*(fraction N-fraction M) := by
  have hp := pos M
  have hq := pos N
  rw [other,other,rise]
  field_simp
  ring

end Double

end ThreeBody.Space.Tidal.LongRange.Impact
