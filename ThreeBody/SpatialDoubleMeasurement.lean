module

public import ThreeBody.SpatialDoubleRelabel

/-! # The four shared quantities for two physical contacts -/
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

lemma measurement (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (h : Jet 14 (inertiaAt M f) t (inertiaAt N g) t) :
    Match M N (aspect (jacobi M f t) d) (aspect (jacobi N g t) w) ∧
    N.energyOf Q W=M.energyOf P V ∧ spinSquare N Q W=spinSquare M P V := by
  have mt := ((j.jet_iff_nine H K k.here).mp (h.mono (by decide))).eight
  have hj := j.fingerprint H
  have hk := mt.seven.symm.fingerprint (k.fingerprint K)
  have hs := (hj.fit.magnitude hk.fit).1
  obtain ⟨he,hv⟩ := hr.both H K j k mt
  rw [he] at k
  obtain ⟨hu,_,ht⟩ := mt.pieces j k H K hv.symm
  have hi : 0 < inertiaAt M f t := j.law.apart
  have hp := Real.sqrt_pos.mpr (Inertia.marker_pos M)
  have hc : marker M=marker N := by
    rw [j.binding_value,k.binding_value,←mt.seven.size,exteriorFit,exteriorFit] at hu
    have hh := (mul_left_inj' (Real.sqrt_pos.mpr hi).ne').mp ((div_left_inj₀ hi.ne').mp hu)
    rw [←Real.sq_sqrt (Inertia.marker_pos M).le,hh,Real.sq_sqrt (Inertia.marker_pos N).le]
  rw [j.normalized_tide,k.normalized_tide,←mt.seven.size,←hc] at ht
  have ha := mul_left_cancel₀ (ambient_pos hp hi).ne' ht
  have hq := h.quartic (recordAt H (regular_launch H) j.here) (recordAt K (regular_launch K) k.here)
    j k hc
  have h₄ := (Axial.at_contact j).symm.trans
    ((congrArg (fun z : ℝ => 72*z) hq).trans (Axial.at_contact k))
  have hp' : 0 < Impact.exterior M (f t) := by
    rw [j.binding_value,exteriorFit]
    positivity
  rw [←hu] at h₄
  refine ⟨⟨hs,hc,ha,?_⟩,he,hv⟩
  apply mul_left_cancel₀ (pow_pos hp' 5).ne'
  simp only [Axial.factor,mul_assoc] at h₄ ⊢
  exact h₄

lemma mass_list (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (j : Sight M (M.energyOf P V) D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (h : Jet 14 (inertiaAt M f) t (inertiaAt N g) t)
    (he : ratioOf M=ratioOf N) (hg : M.G=N.G) :
    (M=N ∨ M=Relabel.reverse N) ∧ N.energyOf Q W=M.energyOf P V := by
  obtain ⟨hm,hv,_⟩ := measurement H K j k hr h
  have hs := recover_mass_ratio (r:=1) ⟨one_pos,by simp [hg]⟩ hm.outer hm.leading he
  exact ⟨order_pair (same_scale.mp hs) hg,hv⟩

end Double

end ThreeBody.Space.Tidal.LongRange.Impact
