module

public import ThreeBody.SpatialSimilarityLaw

/-! # Response of every coefficient to Newtonian similarity -/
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


namespace Similarity
variable {l : ℝ} {X : Trial t} {Y : Trial s}

lemma rate (ha : AnalyticAt ℝ p 0) (l : ℝ) (n : ℕ) :
    iteratedDeriv n (fun u => p (l*u)) 0=l^n*iteratedDeriv n p 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto (fun u => l*u) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul l
    have hd : deriv (fun u => p (l*u)) =ᶠ[𝓝 0] (fun u => l*deriv p (l*u)) := by
      filter_upwards [ht.eventually ha.eventually_analyticAt] with u hu
      exact (Uniform.scale_deriv hu.differentiableAt.hasDerivAt).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',hd.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field,ih ha.deriv,pow_succ']
    ring

def weight (l : ℝ) (n : ℕ) := ((l^2)⁻¹)^2*l^n

lemma positive (hl : 0<l) (n : ℕ) : 0<weight l n := by unfold weight; positivity

lemma row (ha : AnalyticAt ℝ (chart (inertiaAt M f) t) 0) (ht : l^3*s=t) (n : ℕ) :
    term (chart (inertiaAt M (motion l f)) s) n =
      weight l n*term (chart (inertiaAt M f) t) n := by
  have h : chart (inertiaAt M (motion l f)) s=
      (fun u => ((l^2)⁻¹)^2*chart (inertiaAt M f) t (l*u)) := by
    funext u
    simp only [chart,inertiaAt,motion,Masses.scale_spread,mul_add,ht,mul_pow]
  rw [h,term,term,iteratedDeriv_const_mul_field,rate ha,weight]
  ring

end Similarity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
