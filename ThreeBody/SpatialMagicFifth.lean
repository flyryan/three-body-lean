module

public import ThreeBody.SpatialMagicBend

/-! # A scalar formula for the sixteenth test on the tilted radial family -/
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

open Ambiguous
open Ejection.Line (pt)
variable {q p' u' v' : ℝ}


namespace Magic

lemma inner (M : Masses) : gm M=M.G*M.m₁*ratioOf M := by
  have hm := M.h₁
  rw [gm,ratioOf]
  field_simp

lemma binding_cube (M : Masses) : binding M^3/signature M=9/2*gm M := by
  have hp := BoundedPair.binding_pos M
  have hg := gm_pos M
  rw [signature,firstCoeff]
  field_simp

lemma quintic_value (M : Masses) :
    quintic M (point M) ray/signature M =
      coreWeight M*strength M^2*(3/4*ratioOf M*Axial.imbalance M*(1-2*share M)*√(1/3)) := by
  have hp := apart M
  have he : binding M^5/signature M=binding M^2*(9/2*(M.G*M.m₁*ratioOf M)) := by
    rw [←inner,←binding_cube]
    ring
  rw [quintic,fifth,mul_div_right_comm,he,coreWeight,strength,A5,A3,A2,pair_square,Axial.imbalance]
  field_simp
  ring

def response (M : Masses) :=
  303/7 + 147/2*ratioOf M*Axial.imbalance M*√(1/3)*(1-2*share M)

lemma full_value (M : Masses) (a : ℝ) :
    degree16 M (point M) (a • point M) ray=coreWeight M*strength M^2*response M := by
  rw [degree16,shape_zero,bend_value,mul_div_assoc,quintic_value,response]
  ring

namespace Twins
variable (h : Twins r s v q M N)
include h

lemma strength_ratio : strength N=r*strength M := by
  have hr := h.pos
  have hq := h.secondary
  rw [strength_eq h.code₁,strength_eq h.code₂,h.ratio₁,h.ratio₂,h.change]
  field_simp

lemma second_scaled : r^2*(ratioOf N*Axial.imbalance N*√(1/3))=
    q*√((1-s)/3)*v^2 := by
  have hr := h.pos
  rw [h.ratio₂,←h.root_share,←h.signed_root]
  field_simp

lemma correction :
    v^2*(1-2*share N)=v^2-s*r/2 := by
  have hv := h.left
  have hh := h.share₂
  rw [eq_div_iff (by positivity)] at hh
  linarith only [hh]

lemma response_gap : response M-r^2*response N=q*test r := by
  have h₁ : response M=303/7+147/2*q*√((1-s)/3)*(1-s/2) := by
    rw [response,h.ratio₁,←h.root_share,h.share₁.symm]
    ring
  have h₂ : r^2*response N=r^2*(303/7)+147/2*q*√((1-s)/3)*(v^2-s*r/2) := by
    rw [response,←h.correction]
    linear_combination (147/2)*(1-2*share N)*h.second_scaled
  rw [h₁,h₂,test,←h.root,←h.a,←h.b]
  linear_combination (303/7)*(r+1)*h.balance

theorem agree (hz : test r=0) (a : ℝ) :
    degree16 M (point M) (a • point M) ray=degree16 N (point N) (a • point N) ray := by
  have hh := h.response_gap
  rw [hz,mul_zero,sub_eq_zero] at hh
  rw [full_value,full_value,h.strength_ratio,hh,core_eq,core_eq,h.leading]
  ring

end Twins
end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
