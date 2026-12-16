module

public import ThreeBody.SpaceFlyoutCoulombOrbitRead

/-! # Selecting the active binary and its limiting orbit from an expanding flight -/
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
lemma Choice.start (h : Choice M f N f') (H : MaximalFlight M Q V D f) :
    ∃ Q' V', MaximalFlight N Q' V' D f' ∧ N.energyOf Q' V' = M.energyOf Q V := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,_,H,rfl⟩
  · exact ⟨_,_,cycle_maximal H,Ejection.Cycle.energy _ _ _⟩
  exact ⟨_,_,cycle_maximal (cycle_maximal H),by rw [Ejection.Cycle.energy,Ejection.Cycle.energy]⟩

structure Selected (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (m : Mode)
    (N : Masses) (g : ℝ → Triple3) (W : E) (X : ℝ → E) : Prop where
  edge : Choice M f N g
  trace : UnboundedTrace M (inertiaAt M f) m
  tag : PairTag N.m₁ W g m
  ray : BinaryEnd.Ray N e D g W
  path : Prediction N e W g X

lemma pick_binary (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (r : Report M (M.energyOf Q V) D f m) (hs : ¬ Split m) :
    ∃ N g W X, Selected M (M.energyOf Q V) D f m N g W X := by
  have hu := r.facts
  cases m with
  | hyperbolicElliptic a =>
    obtain ⟨N,g,hc,rfl,hb,_⟩ := pick (P:=Inertia.Binary D) hu
    obtain ⟨_,_,H',he⟩ := hc.start H
    obtain ⟨W,hw,hg⟩ := BinaryEnd.of_outcome H' hd hb
    rw [he] at hg
    obtain ⟨X,hx⟩ := hg.prediction
    exact ⟨_,_,_,_,hc,r.trace,Or.inl ⟨rfl,hw,X,hx.toRepeats⟩,hg,hx⟩
  | parabolicElliptic a =>
    obtain ⟨N,g,hc,rfl,hg⟩ := pick (P:=Inertia.SlowBinary) hu.2
    have hr := BinaryEnd.of_slow (hc.flight H.flight) hd hg hu.1
    obtain ⟨X,hx⟩ := hr.prediction
    exact ⟨_,_,_,_,hc,r.trace,Or.inr ⟨rfl,rfl⟩,hr,hx⟩
  | _ => first | exact (hs trivial).elim | exact False.elim hu

lemma select (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (hi : Tendsto (inertiaAt M f) atTop atTop)
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) (hn : ¬ Level h p) :
    ∃ m N g W X, Selected M (M.energyOf Q V) D f m N g W X := by
  obtain ⟨m,r⟩ := Inertia.expanding H hd hi
  refine ⟨m,pick_binary H hd r fun h₀ => hn ?_⟩
  exact ha.level ((dispersed r.edges h₀).level H.flight hd hh)

end Echo

end Tidal.LongRange

end ThreeBody.Space
