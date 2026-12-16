module

public import ThreeBody.SpatialMagicMasses
public import ThreeBody.SpaceFlyoutCoulombImpactOrderComparison

/-! # A common tilted ray and its signed third moment -/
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

def ray : E := !₂[-√(1/3),√(2/3),0]

lemma ray_unit : ‖ray‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [norm3,ray,div_pow]

lemma projection (M : Masses) : cosine (point M) ray= -√(1/3) := by
  rw [cosine,distance,point]
  have hh := Ambiguous.radius_pos M
  simp [dot3,pt,ray]
  field_simp

lemma zero (M : Masses) : aspect (point M) ray=0 := by
  rw [cosine_sq,projection,neg_sq,Real.sq_sqrt (by norm_num)]
  ring

lemma positive (hm : M.m₂>M.m₃) : 0 < Axial.imbalance M :=
  sub_pos.mpr ((div_lt_div_iff_of_pos_right (add_pos M.h₂ M.h₃)).mpr hm)

lemma unit_radius (hm : marker M=1) : A0 M/‖point M‖=1 := by
  rw [polarity]
  exact unit_field hm

lemma moment (hm : marker M=1) :
    72*quartic M (point M) ray=Axial.factor M*Axial.fourth 0 := by
  rw [Axial.normalized M (apart M),unit_radius hm,zero,one_pow,one_mul,Axial.factor]

namespace Twins
variable (h : Twins r s v q M N)
include h

lemma signed_root : v*r*Axial.imbalance N=Axial.imbalance M := by
  exact (sq_eq_sq₀ (mul_pos (mul_pos h.left h.pos) (positive h.unequal₂)).le
    (positive h.unequal₁).le).mp h.imbalance

lemma root_share : Axial.imbalance M*√(1/3)=√((1-s)/3) := by
  apply (sq_eq_sq₀ (mul_nonneg (positive h.unequal₁).le (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),imbalance_sq,h.share₁,
    Real.sq_sqrt (by linarith only [h.split_lt])]
  ring

lemma skew : Axial.signed M (point M) ray=Axial.signed N (point N) ray := by
  have hr := h.pos
  have hv := h.left
  have hq := h.secondary
  rw [Axial.signed,Axial.signed,zero,zero,projection,projection,h.ratio₁,h.ratio₂,
    h.change,h.scaled_weight,←h.signed_root]
  field_simp

lemma third : binding M*octupole M (point M) ray=binding N*octupole N (point N) ray := by
  have hf := signed_eq M (apart M) ray
  have hg := signed_eq N (apart N) ray
  rw [unit_size,h.code₁,h.skew] at hf
  rw [unit_size,h.code₂] at hg
  linarith only [hf,hg]

lemma fourth : quartic M (point M) ray=quartic N (point N) ray := by
  have hf := moment h.code₁
  rw [h.factors,←moment h.code₂] at hf
  linarith only [hf]

end Twins
end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
