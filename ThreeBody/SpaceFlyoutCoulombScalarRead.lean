module

public import ThreeBody.SpaceFlyoutCoulombChooseEdge

/-! # What can be recovered when the total size tends to infinity? -/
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

lemma Blur.pass (h₀ : Blur h (fun t => p t-q t))
    (hq : Tendsto (bend h q) atTop (𝓝 a)) : Tendsto (bend h p) atTop (𝓝 a) := by
  rw [Blur,sub_bend] at h₀
  have he := h₀.add hq
  rw [zero_add] at he
  exact he.congr fun _ => by ring

lemma Agree.flip (h₀ : Agree h p q) : Agree h q p := by
  have rev (k : ℝ) (hk : Blur k (fun t => p t-q t)) :
      Blur k (fun t => q t-p t) := by
    rw [Blur,sub_bend] at hk ⊢
    simpa only [neg_sub,neg_zero] using hk.neg
  exact ⟨rev _ h₀.1,rev _ h₀.2⟩

lemma Agree.level (h₀ : Agree h p q) (hq : Level h q) : Level h p := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hq
  exact ⟨⟨a,h₀.1.pass ha⟩,⟨b,h₀.2.pass hb⟩⟩

/-- A physical witness to a fit of the data. At positive escape speed a
continuous periodic limiting pair is part of the conclusion. -/
def Explains (h : ℝ) (p : ℝ → ℝ) (M : Masses) (e : ℝ) (D : Set ℝ)
    (f : ℝ → Triple3) (m : Mode) :=
  ∃ N g W, Choice M f N g ∧ Apart N e D g W ∧ PairTag N.m₁ W g m ∧
    Model h p (leading N W) (coefficient N) e (inside N g)

theorem read_report (H : Flight M e D f) (hd : Ici 0 ⊆ D) (r : Report M e D f m)
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) :
    (Split m ∧ Level h p ∧ ∀ l > 0, Tendsto (bend l (inertiaAt M f)) atTop (𝓝 (4*e*l^2))) ∨
      Explains h p M e D f m := by
  rcases classify H hd r with ⟨hs,hg⟩|⟨N,g,W,hc,hg,hw⟩
  · exact Or.inl ⟨hs,ha.level (hg.level H hd hh),fun _ hl => hg.energy H hd hl⟩
  rw [←hc.trace] at ha
  exact Or.inr ⟨N,g,W,hc,hg,hw,ha.model (hg.model hh)⟩

/-- Only scalar data enter the inference rule. -/
def Energy (h : ℝ) (p : ℝ → ℝ) (e : ℝ) :=
  ∃ a k q, Model h p a k e q

variable (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
  (hi : Tendsto (inertiaAt M f) atTop atTop)
  (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) (hv : ¬ Level h p)
include H hd hi hh ha hv

theorem detect :
    ∃ m, Reading M (inertiaAt M f) m ∧ Explains h p M (M.energyOf Q V) D f m := by
  obtain ⟨m,r⟩ := Inertia.expanding H hd hi
  refine ⟨m,Or.inr (Or.inr ⟨hi,r.trace⟩),?_⟩
  exact (read_report H.flight hd r hh ha).resolve_left (fun ht => hv ht.2.1)

/-- The scalar fit has a unique energy and it is the physical one. This
conclusion requires no information about which pair or any masses. -/
theorem recover_energy (e' : ℝ) : Energy h p e' ↔ e' = M.energyOf Q V := by
  obtain ⟨_,_,_,_,_,_,_,_,j⟩ := detect H hd hi hh ha hv
  constructor
  · rintro ⟨_,_,_,g⟩
    exact (g.unique j hh hv).2.2.1
  rintro rfl
  exact ⟨_,_,_,j⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
