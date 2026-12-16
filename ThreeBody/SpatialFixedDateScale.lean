module

public import ThreeBody.SpatialFixedDateAdmits
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeExact

/-! # Transporting first contacts of a named pair and their first unequal coefficients -/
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


namespace Dates
open Resolution Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

variable {Q' V' : Triple3} {g' : ℝ → Triple3}

def rise (moving : Bool) (r : ℝ) : Prop := if moving then 0<r else r=0

structure Passage (M : Masses) (Q V : Triple3) (f : ℝ → Triple3) (t : ℝ)
    (moving : Bool) : Prop where
  maximal : MaximalFlight M Q V univ f
  positive : 0<t
  before : ∀ s∈Ico 0 t, Sundman.ordinary (f s)
  hit : lengthAt f t=0
  rate : rise moving (deriv (inertiaAt M f) t)

variable {b₀ : Bool}

lemma scaled_hit (ht : l^3*s=t) (h : lengthAt f t=0) :
    lengthAt (Similarity.motion l f) s=0 := by
  rw [lengthAt,Similarity.motion,ht]
  simp only [lengthAt,Detection.innerRadius,Burrau.pair,norm_eq_zero,sub_eq_zero] at h
  simp [Detection.innerRadius,Burrau.pair,h]

lemma Passage.scale (j : Passage M Q V f t b₀) (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) :
    Passage M ((l^2)⁻¹ • Q) (l • V) (Similarity.motion l f) s b₀ := by
  have H := Similarity.global hl j.maximal
  have hc := scaled_hit ht j.hit
  refine ⟨H,hs,?_,hc,?_⟩
  · intro u hu
    rw [Similarity.motion,Scale.regular_iff (by positivity)]
    exact j.before _ ⟨mul_nonneg (pow_pos hl _).le hu.1,
      (mul_lt_mul_of_pos_left hu.2 (pow_pos hl 3)).trans_eq ht⟩
  rw [←third_row H (mem_univ _) (Alternatives.collision hc),
    Similarity.row (analytic_chart j.maximal (regular_launch j.maximal) (mem_univ t)) ht,
    third_row j.maximal (mem_univ _) (Alternatives.collision j.hit)]
  have hr := j.rate
  cases b₀
  · change deriv (inertiaAt M f) t=0 at hr
    simp [rise,hr]
  exact mul_pos (Similarity.positive hl _) hr

lemma match_scale (H : MaximalFlight M Q V univ f) (K : MaximalFlight M Q' V' univ g)
    (hl : 0<l) (ht : l^3*s=t) :
    Jet n (inertiaAt M (Similarity.motion l f)) s (inertiaAt M (Similarity.motion l g)) s ↔
      Jet n (inertiaAt M f) t (inertiaAt M g) t := by
  rw [term_jet,term_jet]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [Similarity.row (analytic_chart H (regular_launch H) (mem_univ t)) ht,
    Similarity.row (analytic_chart K (regular_launch K) (mem_univ t)) ht,
    mul_right_inj' (Similarity.positive hl _).ne']

end Dates
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
