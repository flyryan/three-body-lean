module

public import ThreeBody.SpaceFlyoutCoulombOrbitUnits

/-! # A steady pair of curvature streams characterizes the circular exception -/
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

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
theorem circle_iff (j : Ray M e D f W) (hr : Repeats f X)
    (z₀ : RadiusLaw (axis M e W) (rate M e W) δ θ (fun t => ‖X t‖))
    (hh : 0 < h) (ha : Echo.Agree h p (inertiaAt M f)) :
    Echo.Level h p ↔ δ = 0 := by
  constructor
  · intro hp
    have hv := (j.steady_iff hh).mp (ha.flip.level hp)
    by_contra hn
    have hx := z₀.varied.mpr (lt_of_le_of_ne z₀.ecc.1 (Ne.symm hn))
    exact Echo.nonconstant hr hx (Echo.round_has_limit hv)
  intro hz
  apply ha.level
  apply (j.steady_iff hh).mpr
  refine ⟨j.bound, (Echo.constant_iff hr _).mpr fun t => ?_⟩
  obtain ⟨u,_,hu⟩ := z₀.solve t
  simpa only [hz,zero_mul,sub_zero,mul_one,j.axis_eq] using hu

lemma weighted_varied (M : Masses) :
    (∃ s t, Echo.wave M X s ≠ Echo.wave M X t) ↔ ∃ s t, ‖X s‖ ≠ ‖X t‖ := by
  constructor
  · rintro ⟨s,t,h⟩
    exact ⟨s,t,fun he => h (congrArg (fun r => √(innerMass M)*r) he)⟩
  rintro ⟨s,t,h⟩
  exact ⟨s,t,fun he => h (mul_left_cancel₀ (Real.sqrt_pos.mpr (inner_pos M)).ne' he)⟩

/-- No masses occur in the definition of the scalar inverse. -/
def Decode (h : ℝ) (p : ℝ → ℝ) (a k e δ θ : ℝ) (q : ℝ → ℝ) :=
  (∃ x, Echo.Model h p a k e x) ∧ Echo.PeriodicFit h p q ∧
    RadiusLaw (fromFitAxis a k e) (fromFitRate a k e) δ θ q

lemma Decode.unique {δ' θ' e' k' : ℝ}
    (hh : 0 < h) (hn : ¬ Echo.Level h p)
    (z₀ : Decode h p a k e δ θ q) (z₁ : Decode h p b k' e' δ' θ' q₀)
    (hδ : 0 < δ) :
    a=b ∧ k=k' ∧ e=e' ∧ q=q₀ ∧ δ=δ' ∧ ∃ m : ℤ, (m:ℝ)*(2*π) = θ'-θ := by
  obtain ⟨⟨_,hu⟩,hx,hf⟩ := z₀
  obtain ⟨⟨_,hv⟩,hy,hg⟩ := z₁
  obtain ⟨ha,hk,he,_⟩ := hu.unique hv hh hn
  have hq := Echo.PeriodicFit.unique hh hn hx hy
  subst q₀
  obtain ⟨_,hd,_,hr⟩ := hf.parameters hδ hg
  exact ⟨ha,hk,he,rfl,hd,hr⟩

lemma Ray.decode (j : Ray M e D f W) (hr : Prediction M e W f X)
    (hh : 0 < h) (ha : Echo.Agree h p (inertiaAt M f)) (hn : ¬ Echo.Level h p) :
    ∃ δ > 0, ∃ θ, Decode h p (Echo.leading M W) (Echo.coefficient M) e δ θ
      (Echo.wave M X) := by
  obtain ⟨δ,θ,hm⟩ := j.measured_law hr
  obtain ⟨γ,η,hu⟩ := profile_radius j hr
  have hp : 0 < γ := lt_of_le_of_ne hu.ecc.1
    (Ne.symm fun hz => hn ((circle_iff j hr.toRepeats hu hh ha).mpr hz))
  have hδ := hm.varied.mp ((weighted_varied M).mpr (hu.varied.mpr hp))
  exact ⟨δ,hδ,θ,⟨_,ha.model (j.model hh)⟩,Echo.periodic_fit j.toApart hr.toRepeats hh ha,hm⟩

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
