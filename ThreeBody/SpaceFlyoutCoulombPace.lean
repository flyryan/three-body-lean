module

public import ThreeBody.SpaceFlyoutCoulombParabolicRay

/-! # An independent classification in the three physical distances -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

/-- A one-edge test in ordinary distances. -/
inductive Pace where
  | tight
  | slow
  | fast

/-- The middle test only needs divergence and vanishing average speed. -/
def Shows (f : ℝ → Triple3) : Pace → Prop
  | .tight => ∃ b : ℝ, ∀ᶠ t in atTop, lengthAt f t ≤ b
  | .slow => Tendsto (lengthAt f) atTop atTop ∧
      Tendsto (fun t => lengthAt f t/t) atTop (𝓝 0)
  | .fast => ∃ b > 0, ∀ᶠ t in atTop, b*t ≤ lengthAt f t

lemma Shows.grows (h : Shows f .fast) : Tendsto (lengthAt f) atTop atTop := by
  obtain ⟨b,hb,hh⟩ := h
  exact tendsto_atTop_mono' atTop hh (tendsto_id.const_mul_atTop hb)

lemma Shows.closed (h : Shows f .tight) (k : Tendsto (lengthAt f) atTop atTop) : False := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨t,ht,hv⟩ := (hb.and (k.eventually (eventually_gt_atTop b))).exists
  exact hv.not_ge ht

lemma Shows.excludes (h : Shows f .slow) (k : Shows f .fast) : False := by
  obtain ⟨b,hb,hh⟩ := k
  have h₀ : Tendsto (fun t => lengthAt f t/t) atTop (𝓝 0) := h.2
  obtain ⟨t,ht,hl,hu⟩ := (hh.and ((eventually_gt_atTop (0:ℝ)).and
    (h₀.eventually_lt_const hb))).exists
  exact hu.not_ge ((le_div_iff₀ hl).mpr ht)

lemma Shows.unique {i j : Pace} (h : Shows f i) (k : Shows f j) : i = j := by
  cases i <;> cases j
  · rfl
  · exact (h.closed k.1).elim
  · exact (h.closed k.grows).elim
  · exact (k.closed h.1).elim
  · rfl
  · exact (h.excludes k).elim
  · exact (k.closed h.grows).elim
  · exact (k.excludes h).elim
  · rfl

/-- The ordered triples use BC, CA and AB. Exactly eleven patterns are possible
when the overall size tends to infinity. Repeated masses can share a tag. -/
def pattern (M : Masses) : Pace → Pace → Pace → Option Mode
  | .fast, .fast, .fast => some .hyperbolic
  | .slow, .slow, .slow => some .parabolic
  | .tight, .fast, .fast => some (.hyperbolicElliptic M.m₁)
  | .fast, .tight, .fast => some (.hyperbolicElliptic M.m₂)
  | .fast, .fast, .tight => some (.hyperbolicElliptic M.m₃)
  | .slow, .fast, .fast => some (.hyperbolicParabolic M.m₁)
  | .fast, .slow, .fast => some (.hyperbolicParabolic M.m₂)
  | .fast, .fast, .slow => some (.hyperbolicParabolic M.m₃)
  | .tight, .slow, .slow => some (.parabolicElliptic M.m₁)
  | .slow, .tight, .slow => some (.parabolicElliptic M.m₂)
  | .slow, .slow, .tight => some (.parabolicElliptic M.m₃)
  | _, _, _ => none

lemma pattern_rotation (M : Masses) (i j k : Pace) :
    pattern (masses M) j k i = pattern M i j k := by
  cases i <;> cases j <;> cases k <;> rfl

def Distances (M : Masses) (f : ℝ → Triple3) (m : Mode) : Prop :=
  ∃ i j k, Shows f i ∧ Shows (rot f) j ∧ Shows (rot (rot f)) k ∧
    pattern M i j k = some m

theorem Distances.unique (h : Distances M f m) (k : Distances M f m') : m = m' := by
  obtain ⟨_,_,_,h₁,h₂,h₃,hh⟩ := h
  obtain ⟨_,_,_,k₁,k₂,k₃,hk⟩ := k
  rw [h₁.unique k₁,h₂.unique k₂,h₃.unique k₃,hk] at hh
  exact Option.some.inj hh.symm

lemma Distances.unshift (h : Distances (masses M) (rot f) m) : Distances M f m := by
  obtain ⟨j,k,i,h₁,h₂,h₃,hh⟩ := h
  exact ⟨i,j,k,h₃,h₁,h₂,(pattern_rotation _ i j k).symm.trans hh⟩

end Inertia

end Tidal.LongRange

end ThreeBody.Space
