module

public import ThreeBody.SpatialFourthUniversal

/-! # Writing the mass term as a product of two positive factors -/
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

def fraction (M : Masses) := 1/(1+ratioOf M)
def code (M : Masses) := 9/2*signature M/marker M
def part (M : Masses) := Axial.weight M^2-3*code M*fraction M
def other (T r : ℝ) := 28*r+20*T-35*T^2/r

lemma code_pos (M : Masses) : 0 < code M :=
  div_pos (mul_pos (by norm_num) (sig_pos M)) (Inertia.marker_pos M)

lemma pos (M : Masses) : 0 < fraction M :=
  one_div_pos.mpr (add_pos one_pos (ratio_pos M))

lemma lower (h : ratioOf N < ratioOf M) : fraction M < fraction N :=
  one_div_lt_one_div_of_lt (add_pos one_pos (ratio_pos N)) (add_lt_add_right h _)

lemma product (M : Masses) : code M*fraction M=Axial.weight M^2*share M := by
  have hp := ratio_pos M
  rw [code,←invariant,cap,fraction,Axial.weight]
  field_simp

lemma part_form (M : Masses) : part M=Axial.weight M^2*(1-3*share M) := by
  rw [part,mul_assoc,product]
  ring

lemma part_pos (M : Masses) : 0 < part M :=
  (part_form M).symm ▸ mul_pos (pow_pos (Axial.weight_pos M) 2) (share_small M)

lemma cube (M : Masses) : Axial.weight M^3=code M*(1-fraction M) := by
  have hp := ratio_pos M
  rw [code,←invariant,cap,fraction,Axial.weight]
  field_simp
  ring

lemma factor (M : Masses) : Axial.factor M=code M*fraction M*part M := by
  rw [product,part_form,Axial.factor]
  ring

lemma angular (M : Masses) (a : ℝ) :
    other (contrast M a) (fraction M)= -(fraction M*Axial.fourth a) := by
  have hp := ratio_pos M
  rw [other,contrast,fraction,Axial.fourth]
  field_simp
  ring

lemma shared (M : Masses) (a : ℝ) :
    code M*(part M*other (contrast M a) (fraction M))=
      -(Axial.factor M*Axial.fourth a) := by
  rw [angular,factor]
  ring

lemma weight_lt (hc : code M=code N) (hr : fraction M < fraction N) :
    Axial.weight N < Axial.weight M := by
  have ht := mul_lt_mul_of_pos_left (sub_lt_sub_left hr 1) (code_pos N)
  rw [←cube,←hc,←cube] at ht
  exact lt_of_not_ge fun hn => ht.not_ge (pow_le_pow_left₀ (Axial.weight_pos M).le hn 3)

lemma part_lt (hc : code M=code N) (hr : fraction M < fraction N) : part N < part M := by
  have hw := pow_lt_pow_left₀ (weight_lt hc hr) (Axial.weight_pos N).le (by decide : 2≠0)
  rw [part,part,hc]
  exact sub_lt_sub hw (mul_lt_mul_of_pos_left hr (mul_pos (by norm_num) (code_pos N)))

end Double

end ThreeBody.Space.Tidal.LongRange.Impact
