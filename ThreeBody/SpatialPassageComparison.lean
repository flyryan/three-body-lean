module

public import ThreeBody.SpatialPassageList
public import ThreeBody.SpatialKeplerRecognition

/-! # Ordinary Kepler orbits and pairwise speeds -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Scattering (Binary Quantified)
variable {X Y : ℝ → E}

/-- A periodic comparison with a regular binary and a fixed outer
escape velocity. Position and velocity errors need only tend to zero. -/
structure Comparison (M : Masses) (f : ℝ → Triple3) (X Y : ℝ → E) (W : E) (T : ℝ) : Prop where
  law : Binary (gm M) X Y T
  leaving : 0 < ‖W‖
  speed : Tendsto (fun t => Flyout.offset M (deriv f t)) atTop (𝓝 W)
  position : Tendsto (fun t => pair (f t)-X t) atTop (𝓝 0)
  velocity : Tendsto (fun t => pair (deriv f t)-Y t) atTop (𝓝 0)
  active : ∀ᶠ t in atTop, HasDerivAt f (deriv f t) t

lemma comparison (H : MaximalFlight M Q V D f) (h : Detection.Hyperbolic M D f) :
    ∃ X Y W T, Comparison M f X Y W T := by
  obtain ⟨_,⟨W,hw,hs⟩,⟨K,l,hr⟩,_⟩ := Scattering.quantified H h
  obtain ⟨z⟩ := Scattering.from_detection H h
  exact ⟨_,_,W,_,hr.law,hw,hs.limit (by decide),hr.position.error.limit (by decide),
    hr.velocity.error.limit (by decide),z.late.mono (fun _ ht => ht.1)⟩

def speedLimit (f : ℝ → Triple3) (i : Side) : Prop :=
  ∃ c : ℝ, Tendsto (rate f i) atTop (𝓝 c)

def fixedNorm (Y : ℝ → E) (W : E) (k : ℝ) : Prop :=
  ∃ c : ℝ, ∀ t, ‖W + k • Y t‖ = c

variable (g : Comparison M f X Y W T)
include g

lemma translate (k : ℝ) (i : Side)
    (hs : ∀ V, vector i V = Flyout.offset M V + k • pair V) :
    Tendsto (fun t => rate f i t - ‖W + k • Y t‖) atTop (𝓝 0) := by
  have hh := ((g.speed.sub_const W).add (g.velocity.const_smul k)).norm
  rw [sub_self,smul_zero,add_zero,norm_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [g.active] with t ht
  rw [rate,(derivative _ ht).deriv,hs,Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  apply le_of_eq
  rw [smul_sub]
  congr 1
  abel

end Tidal.Passage

end ThreeBody.Space
