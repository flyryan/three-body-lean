module

public import ThreeBody.SpatialSweepDecision

/-! # Two genuinely different escaping orbits agree through order 17 -/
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
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Magic
open Double

lemma Joined.seventeen (h : Joined M N e a t P V Q W D F f g) :
    Jet 17 (inertiaAt M f) t (inertiaAt N g) t :=
  (Trial.no_spin (collision h.one) h.spin.1 h.exactly.2.2.1).1

theorem Joined.exactly17 (h : Joined M N e a t P V Q W D F f g) :
    (observed h.one).ExactlyTwo (observed h.two) 17 :=
  h.exact_of (by decide) h.seventeen

theorem Strong.exactly17 (h : Strong M N e a t P V Q W D F f g) :
    (observed h.one).ExactlyTwoFree (observed h.two) 17 :=
  h.toJoined.exactly17.free (by decide) (passes h.one h.moving.1 h.pass₁)

/-- For any energy and slope the two mass lists realize an
order-17 record with exactly two histories at the given totals. -/
theorem sharp17 :
    ∃ M N : Masses, DifferentMasses M N ∧ ∀ e a : ℝ,
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
        ∃ h : Joined M N e a t P V Q W D F f g, (observed h.one).ExactlyTwo (observed h.two) 17 := by
  obtain ⟨M,N,hd,ha⟩ := sharp
  refine ⟨M,N,hd,fun e a => ?_⟩
  filter_upwards [ha e a] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,h,_⟩ := ht
  exact ⟨P,V,Q,W,D,F,f,g,h,h.exactly17⟩

/-- Both members escape, and the order-17 size record alone
leaves exactly two possible orbits. -/
theorem sharp17_free :
    ∃ M N : Masses, ∃ e a : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
      ∃ h : Strong M N e a t P V Q W D F f g,
        (observed h.one).ExactlyTwoFree (observed h.two) 17 := by
  obtain ⟨M,N,e,a,ha⟩ := sharp_free
  refine ⟨M,N,e,a,?_⟩
  filter_upwards [ha] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,h,_⟩ := ht
  exact ⟨P,V,Q,W,D,F,f,g,h,h.exactly17⟩

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
