module

public import ThreeBody.SpaceFlyoutCoulombImpactSurvey

/-! # The three omitted masses and the energy from collision observations alone -/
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
lemma Pulse.distinct (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D)
    (h₁ : Pulse (inertiaAt M f) s η) (h₂ : Pulse (inertiaAt M f) t β)
    (ha : Excluded M f s a) (hb : Excluded M f t b) : η ≠ β ↔ a ≠ b := by
  obtain ⟨N,hN,rfl,rfl⟩ := (h₁.true_mass H hs a).mp ha
  obtain ⟨N₁,hN₁,rfl,rfl⟩ := (h₂.true_mass H ht b).mp hb
  exact not_congr (sig_label (hN.relative hN₁))

/-- No assumptions on the energies, inertia levels, or orientation. -/
theorem survey_iff (H : MaximalFlight M Q V D f) (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D) :
    (∃ η β α, Survey (inertiaAt M f) s t u η β α) ↔
    ∃ a b c, Excluded M f s a ∧ Excluded M f t b ∧ Excluded M f u c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  constructor
  · rintro ⟨η,β,α,j⟩
    obtain ⟨a,b,c,_,_,ha,hb,hc⟩ := j.solve H hs ht hu
    exact ⟨a,b,c,ha,hb,hc,(j.A.distinct H hs ht j.B ha hb).mp j.ab,
      (j.A.distinct H hs hu j.C ha hc).mp j.ac,(j.B.distinct H ht hu j.C hb hc).mp j.bc⟩
  rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩
  obtain ⟨η,hη⟩ := pulse_of H hs ha
  obtain ⟨β,hβ⟩ := pulse_of H ht hb
  obtain ⟨α,hα⟩ := pulse_of H hu hc
  exact ⟨η,β,α,hη,hβ,hα,(hη.distinct H hs ht hβ ha hb).mpr hab,
    (hη.distinct H hs hu hα ha hc).mpr hac,(hβ.distinct H ht hu hα hb hc).mpr hbc⟩

lemma matched (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hg : N.G=M.G) (hs : s ∈ D) (hs' : s ∈ D')
    (h : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (hm : Ordered M a b c) (hn : Ordered N a b c)
    (ha : Excluded M f s a) (hb : Excluded N f' s a) :
    18*M.energyOf Q V*inertiaAt M f s+spinSquare M Q V =
      18*N.energyOf Q' V'*inertiaAt M f s+spinSquare N Q' V' := by
  have j := at_slot H hs ha hm.encode
  have k := (at_slot H' hs' hb hn.encode).transport h.symm
  rw [hg,show N.total=M.total from hn.total.trans hm.total.symm] at k
  have he := (j.compare k).2
  rw [prediction,prediction] at he
  linarith only [he]

theorem Survey.constants (j : Survey (inertiaAt M f) s t u η β α)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f') (hg : N.G=M.G)
    (hs : s ∈ D) (ht : t ∈ D) (hu : u ∈ D) (hs' : s ∈ D') (ht' : t ∈ D') (hu' : u ∈ D')
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (h₃ : inertiaAt M f =ᶠ[𝓝 u] inertiaAt N f') (hd : inertiaAt M f s ≠ inertiaAt M f t) :
    M.energyOf Q V=N.energyOf Q' V' ∧ spinSquare M Q V=spinSquare N Q' V' := by
  obtain ⟨a,b,c,_,⟨hM,ha,hb,_⟩,hN,ha',hb',_⟩ := j.two_systems H H' hg hs ht hu hs' ht' hu' h₁ h₂ h₃
  have hsa := matched H H' hg hs hs' h₁ hM hN ha ha'
  have htb := matched H H' hg ht ht' h₂ hM.rot hN.rot hb hb'
  have he : M.energyOf Q V=N.energyOf Q' V' := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
    linarith only [hsa,htb]
  rw [he] at hsa
  exact ⟨he,add_left_cancel hsa⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
