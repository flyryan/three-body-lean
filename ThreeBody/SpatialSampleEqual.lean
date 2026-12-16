module

public import ThreeBody.SpatialSampleBlocks

/-! # Determining the internal energy sign when all three masses agree -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Many (empty)
variable {j : Data}

lemma Equal.cycle (hm : Equal M) : masses M=M := by
  simp only [Equal] at hm
  cases M
  obtain ⟨h₁,h₂⟩ := hm
  dsimp only at h₁ h₂
  subst_vars
  rfl

lemma Equal.actual (hm : Equal M) (hx : X.mass=M) (hh : X.hit) :
    ∃ i, Encodes X i ∧ ∃ R l, ScaleFor i M R l := by
  obtain ⟨v⟩ := X.view hh
  obtain ⟨i,hd,he⟩ := describe_all v
  have hv : v.mass=M := by
    rcases v.cycle with h|h|h
    · exact h.1.trans hx
    · rw [h.1,hx,hm.cycle]
    rw [h.1,hx,hm.cycle,hm.cycle]
  exact ⟨i,he,by rw [←hv];exact hd.units⟩

lemma Equal.constants (hm : Equal M) (h : ScaleFor i M R ℓ) :
    i.g=3*i.h ∧ i.w=0 := by
  constructor
  · rw [←h.full,←h.single,Masses.total,←hm.1,←hm.2]
    ring
  rw [←h.shift,Flyout.left,Flyout.right,←hm.1,←hm.2,sub_self,zero_mul]

lemma positive_coefficient (hh : 0<j.h) (hg : j.g=3*j.h) :
    0<j.g/12+(second j.h i.z+second j.h j.z)/22 := by
  rw [hg,second,second]
  linarith only [mul_nonneg hh.le (sq_nonneg i.z),mul_nonneg hh.le (sq_nonneg j.z),hh]

lemma sign_recovered (h : Pair empty i j) (hg : j.g=3*j.h) (hw : j.w=0)
    (hc : i.c12=j.c12) : i.a=j.a := by
  have h₈ : i.c8=j.c8 := h.rows 8 (by simp [empty,Prior.rows])
  rw [Data.c8,Data.c8,h.common.cusp] at h₈
  have ha : i.a^2=j.a^2 := mul_left_cancel₀ h.bValid.cusp.ne' (by linarith only [h₈])
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with ha|ha
  · exact ha
  have he := h.sixth (Or.inl rfl)
  rw [Data.c12,Data.c12,h.common.size,h.common.cusp,h.common.gravity,h.common.radial,
    h.common.pull,h.common.skew,hw,third,third] at hc
  have hu : j.Λ*(i.a-j.a)*(j.g/12+(second j.h i.z+second j.h j.z)/22)=0 := by
    rw [ha] at hc he ⊢
    linear_combination hc+j.g/12*he
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right
    (positive_coefficient h.bValid.single hg).ne')).resolve_left h.bValid.cusp.ne')

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
