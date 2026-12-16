module

public import ThreeBody.SpatialFourthUniversal

/-! # A continuous family of unequal mass pairs at the zero of the second Legendre polynomial -/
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
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

def split (r : ℝ) := 4/(r^2+r+4)
def square (r : ℝ) := split r*r+(1-split r)/r^2
def multiplier (r : ℝ) := √(square r)
def ratio (r : ℝ) := (r-1)/(1-multiplier r^3)
def reduced (r : ℝ) := ratio r*multiplier r^3/r

/-- A scalar test for the sign of the difference at order sixteen. -/
def test (r : ℝ) :=
  147/2*√((1-split r)/3)*(1-square r+split r*(r-1)/2) -
    303/7*(r+1)*(1-square r*multiplier r)

structure Curve (r s v q : ℝ) : Prop where
  bigger : 1 < r
  a : s=split r
  b : v=multiplier r
  c : q=ratio r

namespace Curve
variable (j : Curve r s v q)
include j

lemma pos : 0 < r := lt_trans one_pos j.bigger

lemma split_pos : 0<s := by
  have h := j.pos
  rw [j.a,split]
  positivity

lemma split_lt : s<1 := by
  have h := j.pos
  rw [j.a,split,div_lt_one (by positivity)]
  linarith only [h,sq_nonneg r]

lemma relation : s*(r^2+r+4)=4 := by
  have h := j.pos
  rw [j.a,split,div_mul_cancel₀ _ (by positivity)]

lemma plus : 0 < square r := by
  have h := j.pos
  have h₁ := j.split_pos
  have h₂ := sub_pos.mpr j.split_lt
  rw [square,←j.a]
  positivity

lemma left : 0<v := j.b.symm ▸ Real.sqrt_pos.mpr j.plus

lemma root : v^2=square r := by
  rw [j.b,multiplier,Real.sq_sqrt j.plus.le]

lemma scaled : v^2=s*r+(1-s)/r^2 := by rw [j.root,square,j.a]

lemma deficit : (1-v^2)*r*(r^2+r+4)=(r-1)^3 := by
  have h := j.pos
  rw [j.scaled,j.a,split]
  field_simp
  ring

lemma small : v<1 := by
  have h := j.pos
  have h₁ := pow_pos (sub_pos.mpr j.bigger) 3
  rw [←j.deficit,mul_assoc] at h₁
  have h₂ := pos_of_mul_pos_left h₁ (by positivity)
  by_contra! hh
  linarith only [h₂,one_le_pow₀ hh (n:=2)]

lemma margin : 0 < 1-v^3 :=
  sub_pos.mpr (pow_lt_one₀ j.left.le j.small (by decide))

lemma balance : q*(1-v^3)=r-1 := by
  rw [j.c,ratio,←j.b,div_mul_cancel₀ _ j.margin.ne']

lemma primary : 0<q := by
  rw [j.c,ratio,←j.b]
  exact div_pos (sub_pos.mpr j.bigger) j.margin

lemma secondary : 0 < q*v^3/r := div_pos (mul_pos j.primary (pow_pos j.left _)) j.pos

lemma change : 1+q=r*(1+q*v^3/r) := by
  rw [mul_add,mul_one,mul_div_cancel₀ _ j.pos.ne']
  linarith only [j.balance]

lemma different : q*v^3/r < q := by
  have h := mul_lt_mul_of_pos_right j.bigger (add_pos one_pos j.secondary)
  linarith only [h,j.change]

lemma split_right : 0 < s*r/v^2 ∧ s*r/v^2 < 1 := by
  have hh := j.left
  have hr := j.pos
  have hs := j.split_pos
  constructor
  · positivity
  rw [div_lt_one (by positivity),j.scaled]
  exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr j.split_lt) (by positivity))

end Curve

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
