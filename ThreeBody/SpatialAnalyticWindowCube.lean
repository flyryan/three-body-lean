module

public import ThreeBody.SpatialAnalyticWindowBounds

/-! # Returning from the convergent series to physical time -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

def liftTime (t : ℝ) := fun u : ℝ => t+u^3

lemma injective (t : ℝ) : Function.Injective (liftTime t) := by
  intro a b he
  exact (show Odd (3:ℕ) by decide).pow_injective (add_left_cancel he)

lemma onto (t : ℝ) : Function.Surjective (liftTime t) := by
  intro s
  rcases le_total t s with ht|ht
  · refine ⟨(s-t)^((↑(3:ℕ):ℝ)⁻¹),?_⟩
    rw [liftTime,Real.rpow_inv_natCast_pow (sub_nonneg.mpr ht) (by decide)]
    ring
  refine ⟨-((t-s)^((↑(3:ℕ):ℝ)⁻¹)),?_⟩
  rw [liftTime,show ∀ y : ℝ, (-y)^3 = -(y^3) from fun _ => by ring,
    Real.rpow_inv_natCast_pow (sub_nonneg.mpr ht) (by decide)]
  ring

def back (t : ℝ) := Function.invFun (liftTime t)

lemma forward (t s : ℝ) : liftTime t (back t s)=s :=
  Function.rightInverse_invFun (onto t) s

lemma back_at (t u : ℝ) : back t (liftTime t u)=u :=
  Function.leftInverse_invFun (injective t) u

lemma radius (h : |s-t|<(ρ:ℝ)^3) : |back t s| < ρ := by
  have he : (back t s)^3=s-t := by
    have hh := forward t s
    unfold liftTime at hh
    linarith only [hh]
  apply (show Odd (3:ℕ) by decide).strictMono_pow.lt_iff_lt.mp
  rwa [←abs_pow,he]

theorem away (hne : s≠t) : AnalyticAt ℝ (back t) s := by
  have h₀ : back t s≠0 := by
    intro h
    apply hne
    simpa [liftTime,h] using (forward t s).symm
  have hl : AnalyticAt ℝ (liftTime t) (back t s) :=
    analyticAt_const.add (analyticAt_id.pow 3)
  have hd : deriv (liftTime t) (back t s)≠0 := by
    rw [show deriv (liftTime t) (back t s) = _ from
      ((hasDerivAt_pow 3 (back t s)).const_add t).deriv]
    positivity
  obtain ⟨g,hg,_,he⟩ := Signal.inverse_at hl hd
  rw [forward] at hg he
  exact hg.congr (he.mono fun y hy => injective t (hy.trans (forward t y).symm))

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
