module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownAdmits

/-! # Realizing two different energies at the same positive collision date -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

open Ejection.Cycle (labels masses)
local notation "rot" => Ejection.Cycle.next

/-- A physical ambiguity at time t, with the total centered energy as
a witness distinguishing the records. -/
def Conflict (M : Masses) (n : ℕ) (t : ℝ) : Prop :=
  ∃ Q V Q' V' D D' f f', MaximalFlight M Q V D f ∧ MaximalFlight M Q' V' D' f' ∧
    t∈D ∧ t∈D' ∧ ¬Sundman.ordinary (f t) ∧
    Jet n (inertiaAt M f) t (inertiaAt M f') t ∧ M.energyOf Q V ≠ M.energyOf Q' V'

lemma Conflict.cycle (h : Conflict M n t) : Conflict (masses M) n t := by
  obtain ⟨_,_,_,_,_,_,_,_,H,K,ht,ht',hb,hj,he⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,cycle_maximal H,cycle_maximal K,ht,ht',
    fun hu => hb ((Ejection.Cycle.ordinary _).mp hu),tied_back hj,energies_back he⟩

lemma Conflict.blocks (h : Conflict M n t) : ¬Suffices M n := by
  obtain ⟨_,_,_,_,_,_,_,_,H,K,ht,ht',hb,hj,he⟩ := h
  intro hs
  have hw := (hs H ht hb K).mp ⟨ht',hj⟩
  exact he (twenty_energy H K ht ht' hb ((twenty_orbit H K ht hb).mpr hw).2)

theorem at_scale {i : Data} {R : ℝ} (hi : Lift.Possible i) (h : Lift.ScaleFor i M R ℓ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ Q V D f, Lift.Launch i M R ℓ t Q V D f := by
  have hx : 0 < ‖Lift.point R‖ := by rw [Lift.length h.far]; exact h.far
  filter_upwards [Fork.actual M (Lift.energy i) hx (Lift.velocity i R) hi.unit] with t ht
  obtain ⟨Q,V,D,f,k⟩ := ht
  exact ⟨Q,V,D,f,hi,h,k⟩

lemma Admits.conflict (h : Admits M n) (hn : n≤19) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Conflict M n t := by
  obtain ⟨d₀,j,k⟩ := h
  obtain ⟨R,ℓ,hp,hq⟩ := j.second
  filter_upwards [at_scale j.first hp,at_scale j.other hq] with t ht ht'
  obtain ⟨_,_,_,_,l⟩ := ht
  obtain ⟨_,_,_,_,r₀⟩ := ht'
  refine ⟨_,_,_,_,_,_,_,_,l.run.maximal,r₀.run.maximal,l.run.sight.here,
    r₀.run.sight.here,Alternatives.collision l.run.sight.zero,?_,?_⟩
  · rw [term_jet]
    intro m hm
    rw [l.coefficient (by omega),r₀.coefficient (by omega)]
    exact Frame.level_sufficient j.valid k hn m hm
  rw [l.run.total,r₀.run.total]
  have hs := Frame.separated j.valid
  linarith only [hs.1,hs.2]

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
