module

public import ThreeBody.SpatialScaleValues

/-! # An algebraic test on each possible set of labels -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

theorem scale_iff :
    matchAt (values M P V) (values N Q W) ↔
    ∃ s, Scale s N M ∧ Equivalent P V (s • Q) (s • W) := by
  refine ⟨?_,fun ⟨_,hs,he⟩ => of_scale hs he⟩
  rintro ⟨h₂,h₃,hg,hx⟩
  have hr : compatible M.G N.G (N.m₁/M.m₁) := ⟨div_pos N.h₁ M.h₁,hg.symm⟩
  have h₁ : N.m₁=N.m₁/M.m₁*M.m₁ := (div_mul_cancel₀ _ M.h₁.ne').symm
  have hs := (scale_step hr h₁ h₂ h₃).symm
  rw [inv_inv] at hs
  refine ⟨_,hs,?_⟩
  rw [←input_iff,input_scale,Real.sq_sqrt hr.1.le]
  exact hx

lemma reweight (k : Naming) (hs : Scale s N M) : Scale s (k.body N) (k.body M) := by
  cases k
  · exact hs
  · exact ⟨hs.pos,hs.two,hs.three,hs.one,hs.grav⟩
  · exact ⟨hs.pos,hs.three,hs.one,hs.two,hs.grav⟩
  · exact ⟨hs.pos,hs.one,hs.three,hs.two,hs.grav⟩
  · exact ⟨hs.pos,hs.two,hs.one,hs.three,hs.grav⟩
  exact ⟨hs.pos,hs.three,hs.two,hs.one,hs.grav⟩

theorem name_iff :
    SameStart M N P V Q W ↔ ∃ k : Naming,
      matchAt (values M P V) (values (k.body N) (k.apply Q) (k.apply W)) := by
  constructor
  · rintro ⟨s,B,k,hs,rfl,h⟩
    rw [k.scaled,k.scaled] at h
    exact ⟨k,of_scale (reweight k hs) h⟩
  rintro ⟨k,h⟩
  obtain ⟨s,hs,he⟩ := scale_iff.mp h
  have hb := Scale.exists_at N hs.pos
  have hj := reweight k hb
  refine ⟨s,_,k,hb,?_,by rwa [k.scaled,k.scaled]⟩
  exact masses_eq (hj.grav.trans hs.grav.symm) (hj.one.trans hs.one.symm)
    (hj.two.trans hs.two.symm) (hj.three.trans hs.three.symm)

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
