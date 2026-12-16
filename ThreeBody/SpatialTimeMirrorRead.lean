module

public import ThreeBody.SpatialTimeMirrorWindow

/-! # The odd coefficients detect disagreement with the reversed flight -/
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


namespace Mirror
open Resolution

namespace Window
variable {h : ℝ → Triple3} {A B : Set ℝ}
  {Q₀ V₀ : Triple3}
variable (j : Window M D f s e r P V Q W A B g h)
include j

lemma left_row (hf : Flight M e D f) (hs : s∈D) (n : ℕ) :
    term (chart (inertiaAt M g) r) n=term (chart (inertiaAt M f) s) n := by
  apply term_eq
  filter_upwards [(cube_near s).eventually (hf.isOpen.mem_nhds hs)] with u hu
  have h₀ : r+u^3+s-r=s+u^3 := by ring
  have hv := (j.past (r+u^3) (by rwa [h₀])).2
  rw [h₀] at hv
  exact congrArg M.spread hv

lemma right_row (H : MaximalFlight M Q₀ V₀ D f)
    (hs : s∈D) (n : ℕ) :
    term (chart (inertiaAt M h) r) n=(-1)^n*term (chart (inertiaAt M f) s) n := by
  have hp : chart (inertiaAt M h) r =ᶠ[𝓝 0]
      fun u => chart (inertiaAt M f) s (-1*u) := by
    have ht : Tendsto (fun u => -1*u) (𝓝 (0:ℝ)) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).const_mul (-1)
    filter_upwards [ht.eventually ((cube_near s).eventually
      (H.flight.isOpen.mem_nhds hs))] with u hu
    have h₀ : s+r-(r+u^3)=s+(-1*u)^3 := by ring
    have hv := (j.future (r+u^3) (by rwa [h₀])).2
    rw [h₀] at hv
    exact congrArg M.spread hv
  rw [term_eq hp,term,term,Similarity.rate
    (analytic_chart H (regular_launch H) hs)]
  ring

lemma comparison (H : MaximalFlight M Q₀ V₀ D f) (he : M.energyOf Q₀ V₀=e)
    (hs : s∈D) (n : ℕ) :
    Jet n (inertiaAt M g) r (inertiaAt M h) r ↔
      ∀ k≤n, k%2=1 → term (chart (inertiaAt M f) s) k=0 := by
  rw [term_jet]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  rw [j.left_row (he ▸ H.flight) hs,j.right_row H hs]
  rcases Nat.even_or_odd k with hk|hk
  · rw [hk.neg_one_pow,one_mul]
    simp [Nat.even_iff.mp hk]
  rw [hk.neg_one_pow,neg_one_mul]
  simp only [Nat.odd_iff.mp hk,true_implies]
  constructor <;> intro h₀ <;> linarith

end Window

end Mirror
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
