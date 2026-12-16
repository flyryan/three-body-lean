module

public import ThreeBody.SpaceFlyoutCoulombImpactFit

/-! # An explicit two-candidate bound for the energy of an unknown system -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
lemma exterior_inj (hx : 0 < a) : exteriorFit b a=exteriorFit c a ↔ b=c := by
  rw [exteriorFit,exteriorFit,div_left_inj₀ hx.ne',mul_left_inj' (Real.sqrt_pos.mpr hx).ne']

namespace Fit
variable (j : Fit p τ η e h ω ι) (k : Fit p τ β e' h₀ μ ε)
include j k

theorem magnitude :
    η=β ∧ |h|=|h₀| ∧ (2*e+exteriorFit ω (p τ)-h/5)=(2*e'+exteriorFit μ (p τ)-h₀/5) := by
  obtain ⟨hs,hb,hh,_⟩ := j.detail.unique k.detail
  exact ⟨hs,measuredSquare_inj.mp hh,hb⟩

theorem exterior_eq (hd : deriv p τ ≠ 0) : ω=μ :=
  (exterior_inj j.positive).mp ((rate_inj j.positive hd).mp (j.detail.unique k.detail).2.2.2)

theorem radial_eq (hm : ω=μ) : 18*e*p τ + ι=18*e'*p τ + ε := by
  have he := (j.sample.compare k.sample).2
  rw [prediction,prediction,hm] at he
  linarith only [he]

theorem possibilities (hm : ω=μ) :
    (h₀=h ∧ e'=e ∧ ε=ι) ∨
    (h₀= -h ∧ e'=e-h/5 ∧ ε=ι+18*h*p τ/5) := by
  obtain ⟨_,hv,hb⟩ := j.magnitude k
  have hr := j.radial_eq k hm
  rw [hm] at hb
  rcases abs_eq_abs.mp hv.symm with ha|ha
  · have he : e'=e := by linarith only [hb,ha]
    rw [he] at hr
    exact Or.inl ⟨ha,he,(add_left_cancel hr).symm⟩
  have he : e'=e-h/5 := by linarith only [hb,ha]
  rw [he] at hr
  exact Or.inr ⟨ha,he,by linarith only [hr]⟩

theorem signs (hm : ω=μ) (hs : 0 ≤ h*h₀) :
    h₀=h ∧ e'=e ∧ ε=ι := by
  rcases j.possibilities k hm with ha|⟨ha,hb,hc⟩
  · exact ha
  have hz : h=0 := by rw [ha] at hs; nlinarith
  simp [hz] at ha hb hc ⊢
  exact ⟨ha,hb,hc⟩

theorem negative_alternative (hm : ω=μ) (hs : ι+18*h*p τ/5 < 0) (hk : 0 ≤ ε) :
    h₀=h ∧ e'=e ∧ ε=ι := by
  rcases j.possibilities k hm with ha|⟨_,_,hc⟩
  · exact ha
  exact False.elim (hs.not_ge (hc ▸ hk))

end Fit

/-- The two cases require no orientation, energy, total mass, mass list
or gravitational constant as inputs. -/
theorem one_moving (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (hd : deriv p τ ≠ 0) (hp : p =ᶠ[𝓝 τ] inertiaAt M f)
    (j : Fit p τ η e h ω ι) :
    (∃ a, Slot M η ω a ∧ Excluded M f τ a) ∧
      ((M.energyOf Q V=e ∧ spinSquare M Q V=ι) ∨
       (M.energyOf Q V=e-h/5 ∧ spinSquare M Q V=ι+18*h*p τ/5)) := by
  obtain ⟨_,w₀,a,hk,ha,hb⟩ := (j.sample.pulse.transport hp).fit H ht
  have k := hb.transport hp.symm
  obtain rfl := j.exterior_eq k hd
  exact ⟨⟨a,hk,ha⟩,(j.possibilities k rfl).imp And.right And.right⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
