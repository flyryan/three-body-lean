module

public import ThreeBody.SpatialMagicCurve

/-! # A real root in a rational interval of width ten to the minus thirty-seven -/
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

def lo : ℝ := 18911017643038467315855949528583167157/10000000000000000000000000000000000000
def hi : ℝ := 9455508821519233657927974764291583579/5000000000000000000000000000000000000

lemma low : 0 < test lo := by
  have hc : (438746727997033808282402730193656794934831/1000000000000000000000000000000000000000000:ℝ) ≤ √((1-split lo)/3) := by
    apply Real.le_sqrt_of_sq_le
    norm_num [lo,split]
  have hv : (980039848292569700789092011968406009904719/1000000000000000000000000000000000000000000:ℝ) ≤ multiplier lo := by
    apply Real.le_sqrt_of_sq_le
    norm_num [lo,square,split]
  unfold test
  norm_num [square,split,lo] at hc hv ⊢
  linarith only [hc,hv]

lemma high : test hi < 0 := by
  have hc : √((1-split hi)/3) ≤ (438746727997033808282402730193656794942939/1000000000000000000000000000000000000000000:ℝ) := by
    rw [Real.sqrt_le_iff]
    norm_num [hi,split]
  have hv : multiplier hi ≤ (61252490518285606299318250748025375618751/62500000000000000000000000000000000000000:ℝ) := by
    rw [multiplier,Real.sqrt_le_iff]
    norm_num [hi,square,split]
  unfold test multiplier
  unfold multiplier at hv
  norm_num [square,split,hi] at hc hv ⊢
  linarith only [hc,hv]

lemma continuous : ContinuousOn test (Icc lo hi) := by
  intro x hx
  have hx' : 0 < x := (show 0 < lo by norm_num [lo]).trans_le hx.1
  unfold test multiplier square split
  apply ContinuousAt.continuousWithinAt
  fun_prop (disch:=positivity)

theorem root : ∃ r ∈ Ioo lo hi, test r=0 :=
  intermediate_value_Ioo' (by norm_num [lo,hi] : lo≤hi) continuous ⟨high,low⟩

theorem curve_zero : ∃ r s v q, Curve r s v q ∧ r∈Ioo lo hi ∧ test r=0 := by
  obtain ⟨r,hr,h⟩ := root
  exact ⟨r,split r,multiplier r,ratio r,⟨lt_trans (by norm_num [lo]) hr.1,rfl,rfl,rfl⟩,hr,h⟩

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
