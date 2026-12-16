module

public import ThreeBody.SpatialAliasMasses

/-! # Two unequal mass lists with matching size invariants -/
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

/-- These equations involve the masses alone. They imply agreement
of the normalized angular quantities for a suitable second direction. -/
structure Pair (M N : Masses) (l : ℝ) : Prop where
  sameG : M.G=1
  otherG : N.G=1
  code : marker M=1
  other : marker N=1
  leading : signature M=signature N
  unequal : M.m₂ > M.m₃
  second : N.m₂ > N.m₃
  incline : 3 < l
  change : 1+ratioOf M=(1+l)*(1+ratioOf N)
  balance : 27*(1+l)*Axial.weight M^2*Axial.imbalance M^2=Axial.weight N^2*Axial.imbalance N^2*gain l

namespace Failure
variable (counter : Failure q v l)
include counter

lemma other_ratio :
    1+q=(1+l)*(1+q*v^3/(1+l)) := by
  have hp := counter.pos
  field_simp
  linarith only [counter.level]

lemma residue (hm : ratioOf M=q) (hn : ratioOf N=q*v^3/(1+l))
    (ha : 4*share M=s) (hb : 4*share N=s*(1+l)/v^2) :
    share M^3*cap (ratioOf M)=share N^3*cap (ratioOf N) := by
  have hl := counter.pos
  have hv := counter.left
  rw [cap,cap,hm,hn, counter.other_ratio]
  rw [←ha] at hb
  rw [show share N=share M*(1+l)/v^2 by linear_combination hb/4]
  field_simp

lemma product (hm : ratioOf M=q) (hn : ratioOf N=q*v^3/(1+l))
    (ha : 4*share M=s) (hb : 4*share N=s*(1+l)/v^2)
    (hc : 27*(1+l)*(1-s)=(v^2-s*(1+l))*gain l) :
    27*(1+l)*Axial.weight M^2*Axial.imbalance M^2=Axial.weight N^2*Axial.imbalance N^2*gain l := by
  have hl := counter.pos
  have hv := counter.left
  have hw : Axial.weight N=v*Axial.weight M := by
    rw [Axial.weight,Axial.weight,hn,hm]
    rw [←ha] at hb
    rw [show share N=share M*(1+l)/v^2 by linear_combination hb/4]
    field_simp
  have hi : v^2*Axial.imbalance N^2=v^2-s*(1+l) := by
    rw [imbalance_sq,hb]
    field_simp
  rw [hw,imbalance_sq M,ha]
  rw [←hi] at hc
  linear_combination Axial.weight M^2 * hc

theorem construct : ∃ M N : Masses, ratioOf M=q ∧ Pair M N l := by
  obtain ⟨s,hs,hv,hu,hb⟩ := counter.splits
  have hq := counter.positive
  have hl := counter.pos
  have hp := counter.left
  obtain ⟨M,h₁,h₂,h₃,h₄,h₅⟩ := masses_with hq hs hu
  obtain ⟨N,k₁,k₂,k₃,k₄,k₅⟩ := masses_with
    (show 0 < q*v^3/(1+l) by positivity)
    (show 0 < s*(1+l)/v^2 by positivity) ((div_lt_one (by positivity)).mpr hv)
  refine ⟨M,N,h₃,h₁,k₁,h₂,k₂,?_,h₅,k₅,counter.small,?_,counter.product h₃ k₃ h₄ k₄ hb⟩
  · exact same_residue h₂ k₂ (counter.residue h₃ k₃ h₄ k₄)
  rw [h₃,k₃,counter.other_ratio]

end Failure

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
