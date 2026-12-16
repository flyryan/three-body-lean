module

public import ThreeBody.SpaceFlyoutCoulombOrbitMarks

/-! # A scalar inverse with physical witnesses at either positive or zero limiting speed -/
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
/-- Every term is defined by the observed scalar and the two fixed delays. -/
structure Fit (h : ℝ) (p : ℝ → ℝ) (a k e c δ θ : ℝ) (q : ℝ → ℝ) : Prop where
  outer : Outer p c
  signal : Decode h p a k e δ θ q
  varies : 0 < δ

lemma Fit.unique (hh : 0 < h) (hn : ¬ Level h p) (j : Fit h p a k₁ e x₁ δ θ q)
    (o : Fit h p b k₂ e' x₂ δ' θ' q₀) :
    a=b ∧ k₁=k₂ ∧ e=e' ∧ x₁=x₂ ∧ q=q₀ ∧ δ=δ' ∧ ∃ m : ℤ, (m:ℝ)*(2*π) = θ'-θ := by
  obtain ⟨ha,hk,he,hq,hd,hm⟩ := j.signal.unique hh hn o.signal j.varies
  exact ⟨ha,hk,he,j.outer.unique o.outer,hq,hd,hm⟩

def Result (h : ℝ) (p : ℝ → ℝ) (M : Masses) (e : ℝ) (W : E) (X : ℝ → E) :=
  ∃ δ θ, Fit h p (leading M W) (coefficient M) e (marker M) δ θ (wave M X)

lemma Selected.fit (j : Selected M e D f m N f' W X)
    (hh : 0 < h) (ha : Sample h p (inertiaAt M f)) (hn : ¬ Level h p) :
    Result h p N e W X := by
  have he := ha.agree
  rw [←j.edge.trace] at he
  obtain ⟨δ,hδ,θ,hg⟩ := j.ray.decode j.path hh he hn
  have hm := exterior_of_tag j.trace j.edge.list j.tag
  exact ⟨δ,θ,hm.transfer ha,hg,hδ⟩

theorem infer (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hi : Tendsto (inertiaAt M f) atTop atTop)
    (hh : 0 < h) (ha : Sample h p (inertiaAt M f)) (hn : ¬ Level h p) :
    ∃ m N g W X, Selected M (M.energyOf Q V) D f m N g W X ∧
      Result h p N (M.energyOf Q V) W X := by
  obtain ⟨m,N,g,W,X,j⟩ := select H hd hi hh ha.agree hn
  exact ⟨m,N,g,W,X,j,j.fit hh ha hn⟩

lemma Result.same (hh : 0 < h) (hn : ¬ Level h p)
    (j : Result h p M e W X) (o : Result h p N e' W' Y) :
    e=e' ∧ leading M W=leading N W' ∧ coefficient M=coefficient N ∧
    marker M=marker N ∧ wave M X=wave N Y := by
  obtain ⟨_,_,hj⟩ := j
  obtain ⟨_,_,ho⟩ := o
  obtain ⟨ha,hk,he,hm,hq,_⟩ := hj.unique hh hn ho
  exact ⟨he,ha,hk,hm,hq⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
