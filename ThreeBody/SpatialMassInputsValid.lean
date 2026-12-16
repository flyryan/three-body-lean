module

public import ThreeBody.SpatialMassInputsRegion

/-! # Exact admissibility test for rational invariant inputs -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Prescribed
open Resolution Resolution.Locator

open ThreeBody.Space.RootSigns.Classify (order level level_ok order_ok)

/-- q is largest mass divided by the sum of the others. z is the squared
difference of the remaining fractions of that sum. -/
def admissible (q z : ℚ) : Bool :=
  decide (1≤2*q ∧ 0≤z ∧ z<1 ∧ z≤(2*q-1)^2)

lemma physical (M : Masses) (hm : M.m₂≤M.m₁ ∧ M.m₃≤M.m₁) :
    1≤2*ratio M ∧ 0≤splitSq M ∧ splitSq M<1 ∧ splitSq M≤(2*ratio M-1)^2 := by
  have hp := left_pos M
  have ht := right_pos M
  have hs := Flyout.split M
  have hb : left M≤ratio M :=
    div_le_div_of_nonneg_right hm.1 (add_pos M.h₂ M.h₃).le
  have hc : right M≤ratio M :=
    div_le_div_of_nonneg_right hm.2 (add_pos M.h₂ M.h₃).le
  refine ⟨by linarith, sq_nonneg _,?_,?_⟩
  · rw [splitSq]
    nlinarith only [mul_pos hp ht,congrArg (fun x : ℝ => x^2) hs]
  rw [splitSq,←sq_abs (left M-right M)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,by linarith⟩) 2

theorem admissible_iff (q z : ℚ) (hg : 0<G) :
    admissible q z=true ↔ ∃ M : Masses, M.G=G ∧
      ratio (heaviest M)=q ∧ splitSq (heaviest M)=z := by
  rw [admissible,decide_eq_true_eq]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    have h₁ : (1:ℝ)≤2*q := by exact_mod_cast ha
    have h₂ : (0:ℝ)≤z := by exact_mod_cast hb
    have h₃ : (z:ℝ)<1 := by exact_mod_cast hc
    have h₄ : (z:ℝ)≤(2*(q:ℝ)-1)^2 := by exact_mod_cast hd
    have he : Real.sqrt z≤2*(q:ℝ)-1 := by
      exact (Real.sqrt_le_iff).mpr ⟨by linarith only [h₁],h₄⟩
    obtain ⟨M,hh,_,_,_,hm,hq,hz⟩ := realize h₂ h₃
      (show (1+Real.sqrt z)/2≤(q:ℝ) by linarith only [he]) hg
    exact ⟨M,hh,by rw [hm,hq],by rw [hm,hz]⟩
  rintro ⟨M,_,ha,hb⟩
  have h := physical _ (heaviest_first M)
  rw [ha,hb] at h
  exact_mod_cast h

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
