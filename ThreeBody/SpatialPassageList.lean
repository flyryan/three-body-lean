module

public import ThreeBody.SpatialPassageSides

/-! # A precise distinction between two formulations of escape -/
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
/-- Two linearly growing distances and a bounded third distance.
This is stated using lengths alone. -/
def LinearPair (f : ℝ → Triple3) : Prop :=
  (∃ R, ∀ᶠ t in atTop, distance f .BC t ≤ R) ∧
  ∃ c > 0, Tendsto (fun t => distance f .AB t / t) atTop (𝓝 c) ∧
    Tendsto (fun t => distance f .AC t / t) atTop (𝓝 c)

namespace Individual

def far (f : ℝ → Triple3) (i : Side) := Tendsto (distance f i) atTop atTop
def finite (f : ℝ → Triple3) (i : Side) := ∃ R, ∀ᶠ t in atTop, distance f i t ≤ R
def fast (f : ℝ → Triple3) (i : Side) := ∃ c > 0, Tendsto (rate f i) atTop (𝓝 c)
def slow (f : ℝ → Triple3) (i : Side) := Tendsto (rate f i) atTop (𝓝 0)
def returns (f : ℝ → Triple3) := ∃ R, ∃ᶠ t in atTop, ∀ i, distance f i t ≤ R
def leaves (f : ℝ → Triple3) := ∀ R, ∃ᶠ t in atTop, ∃ i, R < distance f i t

/-- A literal velocity-based list using the derivatives of individual
interbody vectors in the first five cases. The last two cases use
only distances. This definition is distinct from LinearPair. -/
def Listed (f : ℝ → Triple3) : Prop :=
  (∀ i, far f i ∧ fast f i) ∨
  ((∀ i, far f i) ∧ ∃ k, slow f k ∧ ∀ i, i ≠ k → fast f i) ∨
  (∃ k, finite f k ∧ ∀ i, i ≠ k → far f i ∧ fast f i) ∨
  (∃ k, finite f k ∧ ∀ i, i ≠ k → far f i ∧ slow f i) ∨
  (∀ i, far f i ∧ slow f i) ∨
  (∀ i, finite f i) ∨
  (leaves f ∧ returns f)

lemma another (i : Side) : ∃ j : Side, j ≠ i := by
  cases i
  · exact ⟨.AB,by intro h;cases h⟩
  · exact ⟨.AC,by intro h;cases h⟩
  exact ⟨.BC,by intro h;cases h⟩

lemma exclude (hr : far f .AB)
    (hs : ∀ i : Side, ∀ c : ℝ, ¬ Tendsto (rate f i) atTop (𝓝 c)) :
    ¬ Listed f := by
  have hn (i) : ¬fast f i := fun ⟨c,_,h⟩ => hs i c h
  have ht (K) : ∀ᶠ t in atTop, K < distance f .AB t := hr.eventually (eventually_gt_atTop _)
  rintro (hh|⟨_,k,hk,_⟩|⟨k,_,hh⟩|⟨k,_,hh⟩|hp|hb|⟨_,K,hK⟩)
  · exact hn .BC (hh .BC).2
  · exact hs k 0 hk
  · obtain ⟨i,hi⟩ := another k
    exact hn i (hh i hi).2
  · obtain ⟨i,hi⟩ := another k
    exact hs i 0 (hh i hi).2
  · exact hs .BC 0 (hp .BC).2
  · obtain ⟨R,hR⟩ := hb .AB
    obtain ⟨t,h₁,h₂⟩ := ((ht R).and hR).exists
    exact h₁.not_ge h₂
  obtain ⟨t,h₁,h₂⟩ := (hK.and_eventually (ht K)).exists
  exact h₂.not_ge (h₁ .AB)

end Individual

theorem distance_and_speed (g : Approach M f m C d W) : LinearPair f ∧ ¬Individual.Listed f :=
  ⟨⟨short g,‖W‖,g.leaving,(separating g).2.2⟩,
    Individual.exclude (escape g).1 (no_limit g)⟩

end Tidal.Passage

end ThreeBody.Space
