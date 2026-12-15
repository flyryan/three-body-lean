module

public import ThreeBody.SpaceFlyoutCoulombPairModes

/-! # The scalar record determines the periodic distance profile point by point -/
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

def wave (M : Masses) (X : ℝ → E) (t : ℝ) := √(innerMass M)*‖X t‖

lemma length_limit (hx : Repeats f X) :
    Tendsto (fun t => lengthAt f t - ‖X t‖) atTop (𝓝 0) := by
  have he := hx.agrees.norm
  rw [norm_zero] at he
  exact squeeze_zero_norm' (Eventually.of_forall fun _ => by
    rw [Real.norm_eq_abs];exact abs_norm_sub_norm_le _ _) he

lemma signal_limit (M : Masses) (hx : Repeats f X) :
    Tendsto (fun t => signal M f t - wave M X t) atTop (𝓝 0) := by
  have he := (length_limit hx).const_mul (√(innerMass M))
  rw [mul_zero] at he
  exact he.congr fun _ => by rw [signal,wave,mul_sub]

lemma wave_eq (hx : Repeats f X) (hy : Repeats f' Y)
    (hr : Tendsto (fun t => signal M f t-signal N f' t) atTop (𝓝 0)) :
    wave M X = wave N Y := by
  obtain ⟨a,ha,hp⟩ := hx.periodic
  obtain ⟨b,hb,hq⟩ := hy.periodic
  apply Scattering.periodic_unique (T:=a) (S:=b)
    (fun t => by rw [wave,wave,hp t]) (fun t => by rw [wave,wave,hq t]) ha hb
  have he := (hr.sub (signal_limit M hx)).add (signal_limit N hy)
  rw [sub_zero,add_zero] at he
  exact he.congr fun _ => by ring

lemma constant_iff (hx : Repeats f X) (a : ℝ) :
    Tendsto (lengthAt f) atTop (𝓝 a) ↔ ∀ t, ‖X t‖ = a := by
  constructor
  · intro h
    obtain ⟨b,hb,hp⟩ := hx.periodic
    have he := h.sub (length_limit hx)
    rw [sub_zero] at he
    have ht : Tendsto (fun t => ‖X t‖) atTop (𝓝 a) :=
      he.congr fun _ => by ring
    have eq : (fun t => ‖X t‖) = fun _ => a :=
      Scattering.periodic_unique (hp.comp fun x => ‖x‖) (S:=1) (fun _ => rfl) hb
        zero_lt_one (by simpa only [sub_self] using ht.sub_const a)
    exact congrFun eq
  intro hh
  have hv := (length_limit hx).add_const a
  rw [zero_add] at hv
  exact hv.congr fun t => by rw [hh t,sub_add_cancel]

lemma nonconstant (hx : Repeats f X) (hn : ∃ s t, ‖X s‖ ≠ ‖X t‖) :
    ¬ ∃ a > 0, Tendsto (lengthAt f) atTop (𝓝 a) := by
  obtain ⟨s,t,he⟩ := hn
  rintro ⟨a,_,h⟩
  have hr := (constant_iff hx a).mp h
  exact he ((hr s).trans (hr t).symm)

theorem waveform (j : Apart M e D f W) (o : Apart N e' D' f' W')
    (hx : Repeats f X) (hy : Repeats f' Y)
    (hh : 0 < h) (hs : Agree h (inertiaAt M f) (inertiaAt N f'))
    (hn : ∃ s t, ‖X s‖ ≠ ‖X t‖) :
    leading M W = leading N W' ∧ coefficient M = coefficient N ∧ e = e' ∧
      wave M X = wave N Y := by
  obtain ⟨he,hk,hv,ht⟩ := j.read o hh hs (nonconstant hx hn)
  exact ⟨he,hk,hv,wave_eq hx hy (signal_compares ht)⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space
