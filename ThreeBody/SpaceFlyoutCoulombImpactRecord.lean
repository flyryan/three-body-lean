module

public import ThreeBody.SpaceFlyoutCoulombImpactLabels

/-! # Each collision yields one exact equation in energy and squared angular momentum -/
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
/-- All constraints after the parameter M use only the scalar trace. -/
def Read (M : Masses) (p : ℝ → ℝ) (τ a e h : ℝ) :=
  ∃ N β, Listed M N ∧ a=N.m₁ ∧ Features τ (signature N) β (sensor p) ∧
    datum p τ β = prediction e (√(marker N)) h (p τ)

lemma spin_cycle (M : Masses) (Q V : Triple3) :
    spinSquare (masses M) (labels Q) (labels V) = spinSquare M Q V := by
  have he : total (masses M) (labels Q) (labels V) = total M Q V := by
    apply vector_eq
    intro x y
    rw [←angular_vector,←angular_vector,cycle_momentum]
  rw [spinSquare,spinSquare,he]

lemma Read.undo (h : Read (masses M) (inertiaAt (masses M) (Ejection.Cycle.next f)) τ a
    ((masses M).energyOf (labels Q) (labels V)) (spinSquare (masses M) (labels Q) (labels V))) :
    Read M (inertiaAt M f) τ a (M.energyOf Q V) (spinSquare M Q V) := by
  rw [Inertia.cycle_trace,Ejection.Cycle.energy,spin_cycle] at h
  obtain ⟨N,β,hN,h⟩ := h
  exact ⟨N,β,hN.unshift,h⟩

lemma direct (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (hz : (f τ).2.1=(f τ).2.2) :
    Read M (inertiaAt M f) τ M.m₁ (M.energyOf Q V) (spinSquare M Q V) := by
  have j := Site.mk H.flight ht (collision_gap hz)
  have he := j.scalar_balance H.flight.origin (regular_start H)
  rw [H.position,H.velocity.deriv] at he
  exact ⟨M,_,Inertia.self M,rfl,j.features,he⟩

theorem record (H : MaximalFlight M Q V D f) (ht : τ ∈ D)
    (h : Excluded M f τ a) :
    Read M (inertiaAt M f) τ a (M.energyOf Q V) (spinSquare M Q V) := by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩
  · exact direct H ht h
  · exact Read.undo (direct (cycle_maximal H) ht h)
  exact Read.undo (Read.undo (direct (cycle_maximal (cycle_maximal H)) ht h))

lemma Read.transport (h : Read M p τ a e ι) (he : p =ᶠ[𝓝 τ] q) : Read M q τ a e ι := by
  obtain ⟨N,β,hN,ha,hb,hp⟩ := h
  refine ⟨N,β,hN,ha,hb.convert ((sensor_agrees he).filter_mono nhdsWithin_le_nhds),?_⟩
  rwa [datum,←he.eq_of_nhds,←he.deriv.eq_of_nhds,←datum]

theorem Read.compare (j : Read M p τ a e ι) (k : Read M p τ b e' ε) :
    a=b ∧ 18*e*p τ+ι = 18*e'*p τ+ε := by
  obtain ⟨N,β,hN,rfl,hb,hp⟩ := j
  obtain ⟨N',γ,hN',rfl,hc,hq⟩ := k
  obtain ⟨he,rfl⟩ := hb.unique hc
  have ha := (sig_label (hN.relative hN')).mp he
  have hm := (hN.relative hN').marker_label.mpr ha
  rw [prediction,hm] at hp
  rw [prediction] at hq
  exact ⟨ha,by linarith only [hp,hq]⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
