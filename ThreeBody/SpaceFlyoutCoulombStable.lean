module

public import ThreeBody.SpaceFlyoutCoulombCubeError

/-! # The five distinguishing coefficients survive bounded timing and size errors -/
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

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

variable {σ y₀ r₀ p₁ p₂ : ℝ → ℝ} {K H₀ : ℝ}

namespace Sample
variable (sam : Sample p p₁ σ K)
include sam

theorem logarithmic (h : Logarithmic p a b) : Logarithmic p₁ a b := by
  have he := sam.log_error h.leading
  unfold Logarithmic at h ⊢
  have ht := (((h.comp sam.clock).mul sam.ratio).mul sam.log_ratio).add he
  rw [mul_one,mul_one,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ),sam.clock.eventually
    (eventually_gt_atTop (1:ℝ))] with t hv hu
  have hr := zero_lt_one.trans hv
  have hs := zero_lt_one.trans hu
  have hv' := Real.log_pos hv
  have hu' := Real.log_pos hu
  simp only [Function.comp_apply]
  field_simp
  ring

theorem fractional (h : Fractional p a b) : Fractional p₁ a b := by
  have he := sam.residual h.leading
  have hi : Scaled (fun t => p (σ t) - a*σ t^2) b := by
    unfold Fractional at h
    have ht := (h.comp sam.clock).mul (sam.ratio.pow 4)
    rw [one_pow,mul_one] at ht
    apply ht.congr'
    filter_upwards [sam.clock.eventually (eventually_gt_atTop (0:ℝ))] with t hu
    simp only [Function.comp_apply]
    field_simp
  apply (hi.add_small (Scaled.tiny (p:=fun t => (p₁ t-a*t^2)-(p (σ t)-a*σ t^2)) he)).congr
  intro t
  simp only [add_sub_cancel]

theorem stable (h : UnboundedTrace M p m) : UnboundedTrace M p₁ m := by
  cases h with
  | fast hh =>
    obtain ⟨a,ha,b,hb,hr,hq⟩ := hh
    exact .fast ⟨a,ha,b,hb,sam.logarithmic hr,hq⟩
  | slow hh =>
    obtain ⟨b,hb,hr⟩ := hh
    exact .slow ⟨b,hb,sam.fractional hr⟩
  | bound h hh =>
    obtain ⟨a,ha,b,hb,hr,hq⟩ := hh
    exact .bound h ⟨a,ha,b,hb,sam.logarithmic hr,hq⟩
  | mixed h hh =>
    obtain ⟨a,ha,hr⟩ := hh
    exact .mixed h ⟨a,ha,sam.fractional hr⟩
  | drift h hh => exact .drift h (sam.fractional hh)

end Sample

end Inertia

end Tidal.LongRange

end ThreeBody.Space
