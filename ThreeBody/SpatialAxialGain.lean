module

public import ThreeBody.SpatialAxialPolynomial

/-! # Bounding the geometric gain from a competing inclination -/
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

namespace Axial

variable {q v l : ℝ}

def gain (l : ℝ) := (3+l)*(3-2*l)^2

lemma expansion (l : ℝ) : gain l = 27-27*l+4*l^3 := by unfold gain; ring

lemma gain_nonneg (hl : 0 ≤ l) : 0 ≤ gain l := by unfold gain; positivity

def gap (v l : ℝ) := 27*(1+l)-v^2*gain l

/-- A mass-ratio test independent of the mass split inside the pair. -/
def Safe (q : ℝ) : Prop := ∀ v : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ gap v (q*(1-v^3))

lemma safe_limit : Safe (6719/1000) := by
  intro v hp hv
  rw [show gap v (6719/1000*(1-v^3)) = (1-v)*endpointPoly v by
    unfold gap gain endpointPoly
    ring]
  exact mul_nonneg (sub_nonneg.mpr hv) (endpoint_nonneg v hp hv)

lemma safe_mono (hb : Safe b) (ha : 0 < a) (hm : a ≤ b) : Safe a := by
  have hp := ha.trans_le hm
  intro v h₀ h₁
  have hh : 0 ≤ 1-v^3 := sub_nonneg.mpr (pow_le_one₀ h₀ h₁)
  have hv : 0 ≤ 1-v^2 := sub_nonneg.mpr (pow_le_one₀ h₀ h₁)
  apply nonneg_of_mul_nonneg_right _ hp
  have h := hb v h₀ h₁
  have hc : 0 ≤ b-a := sub_nonneg.mpr hm
  have hs : 0 ≤ b^2-a^2 := sub_nonneg.mpr (pow_le_pow_left₀ ha.le hm _)
  have he : b*gap v (a*(1-v^3)) = a*gap v (b*(1-v^3))+
      27*(b-a)*(1-v^2)+4*v^2*a*b*(b^2-a^2)*(1-v^3)^3 := by
    unfold gap
    rw [expansion,expansion]
    ring
  rw [he]
  positivity

theorem safe_of_small (hp : 0 < q) (hb : q ≤ 6719/1000) : Safe q :=
  safe_mono safe_limit hp hb

/-- The universal polynomial bound above cannot be rounded up to 6.72.
This statement concerns the bound and supplies no physical counterexample. -/
theorem failure : ¬Safe (672/100) := by
  intro h
  have hn := h (59/100) (by norm_num) (by norm_num)
  norm_num [gap,gain] at hn

end Axial

end ThreeBody.Space.Tidal.LongRange.Impact
