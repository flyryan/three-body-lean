module

public import ThreeBody.SpaceFlyoutCoulombOrbitCompete

/-! # Determination of masses, escape speed and the limiting pair distance -/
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

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Ejection.Cycle (masses)
open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

open BinaryEnd (Prediction RadiusLaw Decode)
open Inertia (BoundMark DriftMark marker UnboundedTrace)
variable {δ' θ' : ℝ}
/-- A competing trajectory may have unrelated initial data and unknown energy.
Only G and the total mass have to be given for the mass reconstruction. -/
def Determines (h : ℝ) (p : ℝ → ℝ) (M : Masses) (e : ℝ) (W : E) (X : ℝ → E) :=
  ∀ (N : Masses) (Q V : Triple3) (D : Set ℝ) (g : ℝ → Triple3),
    MaximalFlight N Q V D g → Ici 0 ⊆ D → Sample h p (inertiaAt N g) →
    ∃ m P g' W' Y, Selected N (N.energyOf Q V) D g m P g' W' Y ∧
      e = N.energyOf Q V ∧ marker M = marker P ∧ coefficient M = coefficient P ∧
      leading M W = leading P W' ∧ wave M X = wave P Y ∧
      (M.G=N.G → M.total=N.total →
        SamePair M P ∧ ‖W‖=‖W'‖ ∧ ∀ t, ‖X t‖=‖Y t‖)

theorem Result.determines (r₀ : Result h p M e W X) (hh : 0 < h) (hn : ¬ Level h p)
    (hd : Dominant M) : Determines h p M e W X := by
  intro N Q V D g H hD ha
  obtain ⟨m,P,g',W',Y,j,k⟩ := infer H hD (r₀.growth ha) hh ha hn
  obtain ⟨he,hl,hi,ho,hx⟩ := r₀.same hh hn k
  refine ⟨m,P,g',W',Y,j,he,ho,hi,hl,hx,fun hg hm => ?_⟩
  obtain ⟨h₁,h₂⟩ := Listed_constants j.edge.list
  obtain ⟨hs,_,hw,hy⟩ := r₀.fixes hh hn hd (hg.trans h₁.symm) (hm.trans h₂.symm) k
  exact ⟨hs,hw,hy⟩

def Reveals (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) :=
  ∃ W X, BinaryEnd.Ray M e D f W ∧ Prediction M e W f X ∧
  ∀ h > 0, ∀ p, Sample h p (inertiaAt M f) →
    ¬ Level h p ∧ Result h p M e W X ∧ Determines h p M e W X

theorem reveal (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (ho : Outcome D f)
    (hr : ∀ h > 0, ∀ p, Agree h p (inertiaAt M f) → ¬ Level h p)
    (hm : Dominant M) : Reveals M (M.energyOf Q V) D f := by
  obtain ⟨W,_,j⟩ := BinaryEnd.of_outcome H hd ho
  obtain ⟨X,hx⟩ := j.prediction
  refine ⟨W,X,j,hx,fun h hh p ha => ?_⟩
  have hn := hr _ hh _ ha.agree
  obtain ⟨δ,hδ,θ,hg⟩ := j.decode hx hh ha.agree hn
  have he : Outer (inertiaAt M f) (marker M) := Or.inl (Inertia.bound_mark H ho)
  have hy : Result h p M (M.energyOf Q V) W X := ⟨δ,θ,he.transfer ha,hg,hδ⟩
  exact ⟨hn,hy,hy.determines hh hn hm⟩

/-- In the parabolic case a slowly departing single body is permitted. -/
theorem read_pair (j : Selected M e D f m N f' W X) (hm : Dominant N)
    (hv : ∃ t s, ‖X t‖ ≠ ‖X s‖) : Reveals N e D f' := by
  refine ⟨W,X,j.ray,j.path,fun h hh p ha => ?_⟩
  have hn := (exact_wave j.ray.toApart j.path.toRepeats hh ha.agree hv).1
  rw [j.edge.trace] at ha
  have hy := j.fit hh ha hn
  exact ⟨hn,hy,hy.determines hh hn hm⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
