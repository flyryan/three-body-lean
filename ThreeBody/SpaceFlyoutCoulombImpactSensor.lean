module

public import ThreeBody.SpaceFlyoutCoulombImpactMotion

/-! # The first two contact signals in the scalar moment of inertia -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
def sensor (p : ℝ → ℝ) := deriv (fun t => deriv p t/2)

lemma sensor_eq (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    sensor (inertiaAt M f) t = 2*e + M.binding (f t) := (Echo.dilation_rate H ht ho).deriv

lemma sensor_agrees (h : p =ᶠ[𝓝 τ] q) : sensor p =ᶠ[𝓝 τ] sensor q :=
  (h.deriv.div (EventuallyEq.rfl (f:=fun _ => (2:ℝ)))).deriv

/-- Exterior binding, finite at a BC contact. -/
def exterior (M : Masses) (P : Triple3) :=
  outerMass M * Detection.gravity M * RadialPhase.outside M P

def exteriorDatum (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  2*e + exterior M (f t)

def finite (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :=
  exteriorDatum M e f t - innerMass M * instant M e f t / 5

def signature (M : Masses) := firstCoeff (gm M) (binding M)

lemma split (M : Masses) (e : ℝ) (f : ℝ → Triple3) (t : ℝ) :
    2*e+M.binding (f t) = binding M/lengthAt f t+exteriorDatum M e f t := by
  have hw := Flyout.weighted_identity M ‖(f t).2.1-(f t).1‖ ‖(f t).2.2-(f t).1‖
  unfold lengthAt innerRadius binding exteriorDatum exterior RadialPhase.outside Detection.gravity
  simp only [div_eq_mul_inv,Masses.binding,pair] at hw ⊢
  linarith only [hw]

lemma sig_pos (M : Masses) : 0 < signature M := feature_positive (gm_pos M) (binding_pos M)

lemma sig_eq (M : Masses) :
    signature M = 2/9 * (M.G^2*(M.m₂*M.m₃)^3/(M.m₂+M.m₃)) := by
  have hg := M.grav
  have hp := add_pos M.h₂ M.h₃
  rw [signature,firstCoeff,gm,binding]
  field_simp

namespace Site
variable (j : Site M e D f τ)
include j


lemma measured : sensor (inertiaAt M f) =ᶠ[𝓝[≠] τ]
    fun t => binding M/lengthAt f t+exteriorDatum M e f t := by
  filter_upwards [j.vicinity] with t ht
  exact (sensor_eq j.flight ht.1 ht.2.2.1).trans (split M e f t)

lemma regular_part : ContinuousAt (exteriorDatum M e f) τ :=
  continuousAt_const.add (continuousAt_const.mul j.exterior)

theorem features :
    Features τ (signature M) (finite M e f τ) (sensor (inertiaAt M f)) := by
  have hh := j.arc.finite_part (binding_pos M)
    (j.regular_part.tendsto.mono_left nhdsWithin_le_nhds)
  have hs : binding M*(2*instant M e f τ)/(10*gm M) =
      innerMass M * instant M e f τ / 5 := by
    have h := gm_pos M
    rw [←Channel.mass_identity M]
    field_simp
    ring
  rw [hs] at hh
  exact hh.convert j.measured.symm

end Site

end Impact

end Tidal.LongRange

end ThreeBody.Space
