module

public import ThreeBody.SpatialFourthConstants

/-! # Recovering positive masses from one collision in either of the two angular ranges -/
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


/-- A condition on one physical collision. It leaves the competing
orbit unrestricted in mass ratios and in direction. -/
structure FourthBand (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3)
    (t : ℝ) (d : E) : Prop extends Sight M (M.energyOf P V) D f t d where
  region : 0 ≤ Axial.fourth (aspect (jacobi M f t) d)

namespace FourthBand
variable (j : FourthBand M P V D f t d)
include j

lemma not_node : ¬Nodal (jacobi M f t) d := by
  intro hn
  have ha : aspect (jacobi M f t) d=4/5 := by
    rw [aspect,sub_eq_iff_eq_add,div_eq_iff (pow_pos j.radius_pos 2).ne']
    unfold Nodal at hn
    linarith only [hn]
  have hh := j.region
  rw [ha,Axial.fourth] at hh
  norm_num at hh

lemma mass_list (k : Sight N (N.energyOf Q W) F g t w)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (h : Jet 14 (inertiaAt M f) t (inertiaAt N g) t)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (hg : M.G=N.G) :
    (M=N ∨ M=Relabel.reverse N) ∧ N.energyOf Q W=M.energyOf P V ∧
      spinSquare N Q W=spinSquare M P V := by
  have mt := ((j.jet_iff_nine H K k.here).mp (h.mono (by decide))).eight
  have hj := j.fingerprint H
  have hk := mt.seven.symm.fingerprint (k.fingerprint K)
  have hs := (hj.fit.magnitude hk.fit).1
  obtain ⟨he,hv⟩ := hr.both H K j.toSight k mt
  rw [he] at k
  obtain ⟨hu,_,ht⟩ := mt.pieces j.toSight k H K hv.symm
  have hi : 0 < inertiaAt M f t := j.law.apart
  have hp := Real.sqrt_pos.mpr (Inertia.marker_pos M)
  have hc : marker M=marker N := by
    rw [j.binding_value,k.binding_value,←mt.seven.size,exteriorFit,exteriorFit] at hu
    have hh := (mul_left_inj' (Real.sqrt_pos.mpr hi).ne').mp ((div_left_inj₀ hi.ne').mp hu)
    rw [←Real.sq_sqrt (Inertia.marker_pos M).le,hh,Real.sq_sqrt (Inertia.marker_pos N).le]
  rw [j.normalized_tide,k.normalized_tide,←mt.seven.size,←hc] at ht
  have ha := mul_left_cancel₀ (ambient_pos hp hi).ne' ht
  have hq := h.quartic (recordAt H (regular_launch H) j.here) (recordAt K (regular_launch K) k.here)
    j.toSight k hc
  have h₄ := (Axial.at_contact j.toSight).symm.trans
    ((congrArg (fun z : ℝ => 72*z) hq).trans (Axial.at_contact k))
  have hp' : 0 < Impact.exterior M (f t) := by
    rw [j.binding_value,exteriorFit]
    positivity
  rw [←hu] at h₄
  have hf : Axial.factor M*Axial.fourth (aspect (jacobi M f t) d) =
      Axial.factor N*Axial.fourth (aspect (jacobi N g t) w) := by
    apply mul_left_cancel₀ (pow_pos hp' 5).ne'
    simp only [Axial.factor,mul_assoc] at h₄ ⊢
    exact h₄
  have hq' := Axial.fourth_unique hs hc ha hf j.region
  have hm := recover_mass_ratio (r:=1) ⟨one_pos,by simp [hg]⟩ hc hs hq'
  exact ⟨order_pair (same_scale.mp hm) hg,he,hv⟩

end FourthBand

end ThreeBody.Space.Tidal.LongRange.Impact
