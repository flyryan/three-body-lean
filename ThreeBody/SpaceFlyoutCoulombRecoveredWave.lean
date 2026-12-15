module

public import ThreeBody.SpaceFlyoutCoulombScalarRead

/-! # Exact scalar recovery of the limiting periodic separation including phase -/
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

def PeriodicFit (h : ℝ) (p q : ℝ → ℝ) :=
  (∃ T : ℝ, 0 < T ∧ Function.Periodic q T) ∧
  ∃ a k e z, Model h p a k e z ∧ Tendsto (fun t => √(z t)-q t) atTop (𝓝 0)

theorem PeriodicFit.unique (hh : 0 < h) (hv : ¬ Level h p)
    (h₁ : PeriodicFit h p q) (h₂ : PeriodicFit h p z₁) : q = z₁ := by
  obtain ⟨⟨T,ht,hp⟩,_,_,_,g,j,hg⟩ := h₁
  obtain ⟨⟨S,hs,hq⟩,_,_,_,u,o,hu⟩ := h₂
  have hgu := (j.unique o hh hv).2.2.2
  have hroot : Tendsto (fun t => √(g t)-√(u t)) atTop (𝓝 0) := by
    have hl := hgu.abs.sqrt
    rw [abs_zero,Real.sqrt_zero] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [j.signal.nonneg,o.signal.nonneg] with t ht hu
    rw [Real.norm_eq_abs]
    simpa only [Real.sq_sqrt ht,Real.sq_sqrt hu] using
      root_difference (Real.sqrt_nonneg (g t)) (Real.sqrt_nonneg (u t))
  apply Scattering.periodic_unique hp hq ht hs
  have he := (hroot.sub hg).add hu
  rw [sub_zero,add_zero] at he
  exact he.congr fun _ => by ring

theorem periodic_fit (j : Apart M e D f W) (hx : Repeats f X)
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) :
    PeriodicFit h p (wave M X) := by
  obtain ⟨T,ht,hp⟩ := hx.periodic
  refine ⟨⟨T,ht,fun t => by rw [wave,wave,hp t]⟩,
    _,_,_,_,ha.model (j.model hh),?_⟩
  exact (signal_limit M hx).congr fun t => by rw [inside_root,signal]

theorem exact_wave (j : Apart M e D f W) (hx : Repeats f X)
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) (hn : ∃ s t, ‖X s‖ ≠ ‖X t‖) :
    ¬ Level h p ∧ (∀ e', Energy h p e' ↔ e'=e) ∧
    ∀ q, PeriodicFit h p q ↔ q = wave M X := by
  have hv : ¬ Level h p := by
    intro hv
    exact nonconstant hx hn (round_has_limit ((j.steady_iff hh).mp (ha.flip.level hv)))
  have hj := ha.model (j.model hh)
  have hw := periodic_fit j hx hh ha
  refine ⟨hv,fun e' => ⟨?_,?_⟩,fun q => ⟨fun hq => hq.unique hh hv hw,?_⟩⟩
  · rintro ⟨_,_,_,o⟩
    exact (o.unique hj hh hv).2.2.1
  · rintro rfl
    exact ⟨_,_,_,hj⟩
  · rintro rfl
    exact hw

/-- Direct physical condition using no model parameters. -/
theorem launch (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (ho : Outcome D f) (hn : ¬ ∃ a > 0, Tendsto (lengthAt f) atTop (𝓝 a))
    (hh : 0 < h) (ha : Agree h p (inertiaAt M f)) :
    ¬ Level h p ∧ (∀ e, Energy h p e ↔ e=M.energyOf Q V) ∧
    ∃ X, Repeats f X ∧ ∀ q, PeriodicFit h p q ↔ q = wave M X := by
  obtain ⟨_,X,_,j,hx⟩ := linear H hd ho
  have hv : ¬ Level h p := fun hv =>
    hn (round_has_limit ((j.steady_iff hh).mp (ha.flip.level hv)))
  have hw := periodic_fit j hx hh ha
  have hj := ha.model (j.model hh)
  refine ⟨hv,fun e => ⟨?_,?_⟩,X,hx,fun q => ⟨fun hq => hq.unique hh hv hw,?_⟩⟩
  · rintro ⟨_,_,_,o⟩
    exact (o.unique hj hh hv).2.2.1
  · rintro rfl
    exact ⟨_,_,_,hj⟩
  · rintro rfl
    exact hw

end Echo

end Tidal.LongRange

end ThreeBody.Space
