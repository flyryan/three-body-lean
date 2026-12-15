module

public import ThreeBody.SpaceFlyoutCoulombThreeWays
public import ThreeBody.SpatialPositiveMotion

/-! # The physical radial derivative at every ordinary or binary time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

/-- All physical times in the forward direction, including isolated contacts. -/
structure Forward (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  law : Ejection.Journey M e D f
  full : Ici 0 ⊆ D
  energy : 0 ≤ e

def inertiaAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := M.spread (f t)
def dilationAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := deriv (inertiaAt M f) t/2
def radiusAt (M : Masses) (f : ℝ → Triple3) (t : ℝ) := √(inertiaAt M f t)

lemma relative_centered (M : Masses) (Q V : Triple3) :
    M.relative (centered M Q) (centered M V) = M.relative Q V := by
  simp only [Masses.relative,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

lemma follower_clear (B₀ : Follows M e D f z) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    Clear z (inverse M e z t) := by
  apply (B₀.run.ordinary t).mp
  rw [←inside (B₀.lives ht),B₀.position ht]
  exact (offset_ordinary M f t).mpr ho

lemma follower_radial (B₀ : Follows M e D f z) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    M.relative (f t) (deriv f t) = radial (z (inverse M e z t)) := by
  have hi := (B₀.run.valid _).radial_eq (follower_clear B₀ ht ho)
  change M.relative (place M e z t) (speed M e z t) = _ at hi
  rw [←inside (B₀.lives ht),B₀.position ht,B₀.rate t ht ho,change,
    relative_centered] at hi
  exact hi

lemma follower_size (H : Flight M e D f) (B₀ : Follows M e D f z) (ht : t ∈ D) :
    HasDerivAt (inertiaAt M f) (2*radial (z (inverse M e z t))) t := by
  have hi := H.laws _ ht
  have hc : ContinuousAt (inertiaAt M f) t := by
    have h : Continuous (M.spread (E:=E)) := by unfold Masses.spread Masses.relative; fun_prop
    exact h.continuousAt.comp hi.cont
  have hh := radial_continuous.continuousAt.comp
    (B₀.run.full.cont.continuousAt.comp (B₀.run.inverse_cont (B₀.lives ht)))
  apply BoundedPair.patch_rate (g:=fun u => 2*radial (z (inverse M e z u))) hc (hh.const_mul 2)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds ht),hi.isolated] with u hu hv
  rw [←follower_radial B₀ hu hv]
  convert! M.spread_deriv ((H.laws u hu).regular hv).2.1.hasDerivAt using 1
  unfold Masses.inward
  ring

lemma follower_eq (H : Flight M e D f) (B₀ : Follows M e D f z) (ht : t ∈ D) :
    dilationAt M f t = radial (z (inverse M e z t)) := by
  rw [dilationAt,(follower_size H B₀ ht).deriv,mul_div_cancel_left₀ _ two_ne_zero]

lemma dilated (H : Flight M e D f) (ht : t ∈ D) :
    HasDerivAt (inertiaAt M f) (2*dilationAt M f t) t ∧ ContinuousAt (dilationAt M f) t := by
  obtain ⟨z,h⟩ := H.follows
  rw [follower_eq H h ht]
  refine ⟨follower_size H h ht,?_⟩
  have hc := radial_continuous.continuousAt.comp
    (h.run.full.cont.continuousAt.comp (h.run.inverse_cont (h.lives ht)))
  exact hc.congr (eventually_of_mem (H.isOpen.mem_nhds ht) fun _ hu =>
    (follower_eq H h hu).symm)

lemma dilation_eq (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    dilationAt M f t = M.relative (f t) (deriv f t) := by
  obtain ⟨z,h⟩ := H.follows
  exact (follower_eq H h ht).trans (follower_radial h ht ho).symm

end Tidal.LongRange

end ThreeBody.Space
