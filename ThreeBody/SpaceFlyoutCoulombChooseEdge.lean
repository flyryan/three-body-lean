module

public import ThreeBody.SpaceFlyoutCoulombDispersed

/-! # Finding the escaping pair whose waveform the scalar data constrain -/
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

/-- Rename the outside body A, preserving the order of the remaining two. -/
def Choice (M : Masses) (f : ℝ → Triple3) (N : Masses) (f' : ℝ → Triple3) : Prop :=
  (N=M ∧ f'=f) ∨ (N=masses M ∧ f'=rot f) ∨
    (N=masses (masses M) ∧ f'=rot (rot f))

lemma Choice.list (hc : Choice M f N f') : Listed M N :=
  hc.imp And.left (Or.imp And.left And.left)

lemma Choice.trace (hc : Choice M f N f') :
    inertiaAt N f' = inertiaAt M f := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact Inertia.cycle_trace _ _
  rw [Inertia.cycle_trace,Inertia.cycle_trace]

lemma Choice.flight (hc : Choice M f N f') (H : Flight M e D f) : Flight N e D f' := by
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H
  · exact Ejection.Cycle.flight H
  exact Ejection.Cycle.flight (Ejection.Cycle.flight H)

lemma pick {P : Masses → (ℝ → Triple3) → Prop} (h : Named M f a P) :
    ∃ N f', Choice M f N f' ∧ a=N.m₁ ∧ P N f' := by
  rcases h with h|h|h
  · exact ⟨M,f,Or.inl ⟨rfl,rfl⟩,h⟩
  · exact ⟨masses M,rot f,Or.inr (Or.inl ⟨rfl,rfl⟩),h⟩
  exact ⟨masses (masses M),rot (rot f),Or.inr (Or.inr ⟨rfl,rfl⟩),h⟩

/-- Each of the two binary cases. Repeated contacts are allowed. -/
def PairTag (a : ℝ) (W : E) (f : ℝ → Triple3) (m : Mode) :=
  (m = .hyperbolicElliptic a ∧ 0 < ‖W‖ ∧ ∃ X, Repeats f X) ∨
  (m = .parabolicElliptic a ∧ W = 0)

theorem classify (H : Flight M e D f) (hd : Ici 0 ⊆ D) (r : Report M e D f m) :
    (Split m ∧ Dispersed f) ∨
    ∃ N f' W, Choice M f N f' ∧ Apart N e D f' W ∧ PairTag N.m₁ W f' m := by
  by_cases hs : Split m
  · exact Or.inl ⟨hs,dispersed r.edges hs⟩
  have hu := r.facts
  right
  cases m with
  | hyperbolicElliptic a =>
    obtain ⟨N,g,hc,rfl,hb,X,W,_,_,hx,hw,hv,_⟩ :=
      pick (P:=Inertia.Binary D) hu
    exact ⟨N,g,W,hc,of_outcome (hc.flight H) hd hb hv,Or.inl ⟨rfl,hw,X,hx⟩⟩
  | parabolicElliptic a =>
    obtain ⟨N,g,hc,rfl,hg⟩ := pick (P:=Inertia.SlowBinary) hu.2
    exact ⟨N,g,0,hc,slow (hc.flight H) hd hg,Or.inr ⟨rfl,rfl⟩⟩
  | _ => first | exact (hs trivial).elim | exact False.elim hu

end Echo

end Tidal.LongRange

end ThreeBody.Space
