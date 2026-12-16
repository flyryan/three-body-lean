module

public import ThreeBody.SpatialMagicBoundary

/-! # Different mass lists with the same residue and fourth angular factor -/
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

structure Twins (r s v q : ℝ) (M N : Masses) : Prop extends Curve r s v q where
  gravity₁ : M.G=1
  gravity₂ : N.G=1
  code₁ : marker M=1
  code₂ : marker N=1
  ratio₁ : ratioOf M=q
  ratio₂ : ratioOf N=q*v^3/r
  share₁ : 4*share M=s
  share₂ : 4*share N=s*r/v^2
  unequal₁ : M.m₂>M.m₃
  unequal₂ : N.m₂>N.m₃

lemma Curve.masses (h : Curve r s v q) : ∃ M N : Masses, Twins r s v q M N := by
  obtain ⟨M,ha,hb,hc,hd,he⟩ := masses_with h.primary h.split_pos h.split_lt
  obtain ⟨N,ha',hb',hc',hd',he'⟩ := masses_with h.secondary h.split_right.1 h.split_right.2
  exact ⟨M,N,h,ha,ha',hb,hb',hc,hc',hd,hd',he,he'⟩

namespace Twins
variable (h : Twins r s v q M N)
include h

lemma different : ratioOf N < ratioOf M := by
  rw [h.ratio₁,h.ratio₂]
  exact h.toCurve.different

lemma transform : share N=share M*r/v^2 := by
  rw [show share M=s/4 by linear_combination h.share₁/4]
  linear_combination h.share₂/4

lemma leading : signature M=signature N := by
  apply same_residue h.code₁ h.code₂
  have hr := h.pos
  have hv := h.left
  rw [cap,cap,h.ratio₁,h.ratio₂,h.change,h.transform]
  field_simp

lemma scaled_weight : Axial.weight N=v*Axial.weight M := by
  have hr := h.pos
  have hv := h.left
  rw [Axial.weight,Axial.weight,h.ratio₁,h.ratio₂,h.transform]
  field_simp

lemma imbalance : (v*r*Axial.imbalance N)^2=Axial.imbalance M^2 := by
  have hr := h.pos
  have hv := h.left
  have hc : (v^2-s*r)*r^2=1-s := by
    rw [h.scaled,add_sub_cancel_left,div_mul_cancel₀ _ (by positivity)]
  rw [mul_pow,mul_pow,imbalance_sq,imbalance_sq,h.share₁,h.share₂]
  field_simp
  linarith only [hc]

lemma fourth_relation : r*(4*v^2-3*s*r)=4-3*s := by
  have hr := h.pos
  rw [h.scaled]
  field_simp
  linear_combination (r-1)*h.relation

lemma factors : Axial.factor M=Axial.factor N := by
  have hv := h.left
  have hr := h.pos
  have hh : 4*(1-3*share M)=4*r*v^2*(1-3*share N) := by
    rw [show share N=s*r/v^2/4 by linear_combination h.share₂/4]
    field_simp
    linarith only [h.fourth_relation,h.share₁]
  rw [Axial.factor,Axial.factor,h.scaled_weight,h.transform]
  rw [h.transform] at hh
  field_simp at hh ⊢
  linear_combination Axial.weight M^4*share M*hh

end Twins
end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
