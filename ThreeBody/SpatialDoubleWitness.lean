module

public import ThreeBody.SpatialDoubleFree
public import ThreeBody.SpatialMagicRoot

/-! # Exactly two solutions to one inverse problem, even when both motions escape -/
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


namespace Magic
open Double

def observed (j : Arrival M e a t P V D f) : Trial t :=
  ⟨M,P,V,D,f,j.maximal,j.sight.here⟩

lemma collision (j : Arrival M e a t P V D f) : (observed j).hit :=
  (labels_split f t).mpr (Or.inl j.sight.zero)

lemma passes (j : Arrival M e a t P V D f) (hm : 0 < deriv (inertiaAt M f) t)
    (hs : Decisive (inertiaAt M f) t (signature M) (Impact.internal M (M.energyOf P V) f t)
      (√(marker M)) (spinSquare M P V)) : (observed j).SignalTest := by
  have hj : Sight M (M.energyOf P V) D f t ray := j.total.symm ▸ j.sight
  let k : (observed j).View :=
    ⟨M,P,V,f,ray,Or.inl ⟨rfl,rfl,rfl,rfl⟩,hj⟩
  exact ⟨collision j,hm.ne',k,Or.inl hs⟩

lemma Joined.exact_of (h : Joined M N e a t P V Q W D F f g) (hn : 16≤n)
    (hj : Jet n (inertiaAt M f) t (inertiaAt N g) t) :
    (observed h.one).ExactlyTwo (observed h.two) n := by
  have hh : (observed h.one).matched (observed h.two) n :=
    ⟨hj,h.two.total.trans h.one.total.symm,h.spin.2.trans h.spin.1.symm⟩
  exact hh.exactly hn (collision h.one) h.distinct

theorem Joined.exactly (h : Joined M N e a t P V Q W D F f g) :
    (observed h.one).ExactlyTwo (observed h.two) 16 := h.exact_of le_rfl h.same

theorem Strong.exactly (h : Strong M N e a t P V Q W D F f g) :
    (observed h.one).ExactlyTwoFree (observed h.two) 16 :=
  h.toJoined.exactly.free (by decide) (passes h.one h.moving.1 h.pass₁)

/-- The same mass lists work for every specified energy and slope.
Either the time derivative or the energy can also vanish. -/
theorem sharp :
    ∃ M N : Masses, DifferentMasses M N ∧ ∀ e a : ℝ,
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
        ∃ h : Joined M N e a t P V Q W D F f g, (observed h.one).ExactlyTwo (observed h.two) 16 := by
  obtain ⟨_,_,_,_,M,N,_,_,_,hd,ha,_⟩ := family
  refine ⟨M,N,hd,fun e a => ?_⟩
  filter_upwards [ha e a] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,h⟩ := ht
  exact ⟨P,V,Q,W,D,F,f,g,h,h.exactly⟩

/-- The size coefficients alone match exactly two classes of orbits.
The energy, angular momentum, gravity, angle and even the mass scale
are not given to a candidate. Both representatives escape. -/
theorem sharp_free :
    ∃ M N : Masses, ∃ e a : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g,
      ∃ h : Strong M N e a t P V Q W D F f g,
        (observed h.one).ExactlyTwoFree (observed h.two) 16 := by
  obtain ⟨_,_,_,_,M,N,_,_,_,_,_,e,a,ha⟩ := family
  refine ⟨M,N,e,a,?_⟩
  filter_upwards [ha] with t ht
  obtain ⟨P,V,Q,W,D,F,f,g,h⟩ := ht
  exact ⟨P,V,Q,W,D,F,f,g,h,h.exactly⟩

end Magic

end ThreeBody.Space.Tidal.LongRange.Impact
