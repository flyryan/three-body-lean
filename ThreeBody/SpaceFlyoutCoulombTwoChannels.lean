module

public import ThreeBody.SpaceFlyoutCoulombTwoLags
public import ThreeBody.SpaceFlyoutCoulombInsideLaw

/-! # Reading inner oscillations from two second differences of total inertia -/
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

/-- Two streams of three-time differences agree up to vanishing absolute error.
The base point t ranges over all sufficiently late physical times. -/
def Agree (h : ℝ) (p q : ℝ → ℝ) :=
  Blur h (fun t => p t-q t) ∧ Blur (√2*h) (fun t => p t-q t)

lemma Agree.drift (hh : 0 < h) (ht : Tendsto (fun t => p t-q t-a*t) atTop (𝓝 b)) :
    Agree h p q :=
  ⟨Blur.linear ht hh,Blur.linear ht (by positivity)⟩

lemma Agree.equal (hp : p =ᶠ[atTop] q) (hh : 0 < h) : Agree h p q := by
  apply Agree.drift (a:=0) (b:=0) hh
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hp] with t ht
  simp [ht]

namespace Apart
variable (j : Apart M e D f W) (o : Apart N e' D' f' W')
include j o

lemma split_lag (hh : 0 < h)
    (h₁ : Blur h (fun t => inertiaAt M f t - inertiaAt N f' t)) :
    leading M W = leading N W' ∧
    Lost h (fun t => inside M f t - inside N f' t) := by
  have hy := (bend_converges j.outer_rates j.curvature hh).sub
    (bend_converges o.outer_rates o.curvature hh)
  have ha := Tendsto.sub h₁ hy
  have ht : Tendsto (bend h (fun t => inside M f t - inside N f' t)) atTop
      (𝓝 (0 - (2*leading M W*h^2 - 2*leading N W'*h^2))) := by
    refine ha.congr fun t => ?_
    simp only [bend,size_eq]
    ring
  obtain ⟨he,hl⟩ := (j.bounded.sub o.bounded).affine ht
  refine ⟨?_,hl⟩
  have eq : (leading M W-leading N W') * (2*h^2) = 0 := by linarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))

theorem split_lags (hh : 0 < h) (hs : Agree h (inertiaAt M f) (inertiaAt N f')) :
    leading M W = leading N W' ∧ Calm (fun t => inside M f t - inside N f' t) := by
  obtain ⟨he,hi⟩ := j.split_lag o hh hs.1
  have hl := (j.split_lag o (show 0 < √2*h by positivity) hs.2).2
  exact ⟨he,calm_pair (Tame.sub j.pulse.tame o.pulse.tame) hh hi hl⟩

end Apart

end Echo

end Tidal.LongRange

end ThreeBody.Space
