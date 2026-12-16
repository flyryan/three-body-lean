module

public import ThreeBody.SpaceFlyoutCoulombImpactConstants

/-! # Recover energy, angular momentum magnitude and two mass combinations from local inertia -/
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
/-- A common signature is equivalent to a common omitted mass value.
Each of the three scalar germs may be taken independently. -/
theorem three (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D)
    (hd : p s ≠ p t) (hg : p s ≠ p u) (hj : p t ≠ p u)
    (h₁ : p =ᶠ[𝓝 s] inertiaAt M f) (h₂ : p =ᶠ[𝓝 t] inertiaAt M f)
    (h₃ : p =ᶠ[𝓝 u] inertiaAt M f) :
    Three p s t u η e ω ι ↔ e=M.energyOf Q V ∧ ι=spinSquare M Q V ∧
      ∃ a, Slot M η ω a ∧ Excluded M f s a ∧ Excluded M f t a ∧ Excluded M f u a := by
  constructor
  · intro j
    obtain ⟨m,a,ha,hsa⟩ := (j.left.transport h₁).identify H hs
    obtain ⟨n,b,hb,htb⟩ := (j.mid.transport h₂).identify H ht
    obtain ⟨r,c,hc,huc⟩ := (j.right.transport h₃).identify H hu
    obtain ⟨rfl,rfl⟩ := ha.eq hb
    obtain ⟨rfl,rfl⟩ := ha.eq hc
    have k : Three p s t u η (M.energyOf Q V) m (spinSquare M Q V) :=
      ⟨(at_slot H hs hsa ha).transport h₁.symm,(at_slot H ht htb ha).transport h₂.symm,
        (at_slot H hu huc ha).transport h₃.symm,hd,hg,hj⟩
    obtain ⟨_,hx,rfl,hz⟩ := j.unique k
    exact ⟨hx,hz,a,ha,hsa,htb,huc⟩
  rintro ⟨rfl,rfl,a,ha,hsa,hta,hua⟩
  exact ⟨(at_slot H hs hsa ha).transport h₁.symm,(at_slot H ht hta ha).transport h₂.symm,
    (at_slot H hu hua ha).transport h₃.symm,hd,hg,hj⟩

theorem three_flights (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D) (hs' : s ∈ D') (ht' : t ∈ D') (hu' : u ∈ D')
    (hsa : Excluded M f s a) (hta : Excluded M f t a) (hua : Excluded M f u a)
    (hd : inertiaAt M f s ≠ inertiaAt M f t) (hg : inertiaAt M f s ≠ inertiaAt M f u)
    (hj : inertiaAt M f t ≠ inertiaAt M f u)
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (h₃ : inertiaAt M f =ᶠ[𝓝 u] inertiaAt N f') :
    M.energyOf Q V=N.energyOf Q' V' ∧ spinSquare M Q V=spinSquare N Q' V' ∧
      ∃ η ω b, Slot M η ω a ∧ Slot N η ω b ∧
        Excluded N f' s b ∧ Excluded N f' t b ∧ Excluded N f' u b := by
  obtain ⟨η,ω,ha,h⟩ := get_sample H hs hsa
  have k : Three (inertiaAt M f) s t u η (M.energyOf Q V) ω (spinSquare M Q V) :=
    ⟨h,at_slot H ht hta ha,at_slot H hu hua ha,hd,hg,hj⟩
  obtain ⟨he,hi,b,hb,hsb,htb,hub⟩ := (three H' hs' ht' hu' hd hg hj h₁ h₂ h₃).mp k
  exact ⟨he,hi,η,ω,b,ha,hb,hsb,htb,hub⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
