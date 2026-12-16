module

public import ThreeBody.SpaceFlyoutCoulombImpactQuadratic

/-! # Consistency of a collision signature within an unknown mass triple -/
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
/-- Identification of the two mass-dependent terms. The first coordinate
of the listed triple is the mass outside the collision. -/
def Slot (M : Masses) (η ω a : ℝ) : Prop :=
  ∃ N, Listed M N ∧ η=signature N ∧ ω=√(marker N) ∧ a=N.m₁

lemma Slot.eq (j : Slot M η ω a) (k : Slot M η μ b) : ω=μ ∧ a=b := by
  obtain ⟨N,hN,rfl,rfl,rfl⟩ := j
  obtain ⟨N',hN',he,rfl,rfl⟩ := k
  have hl := hN.relative hN'
  have ha := (sig_label hl).mp he
  exact ⟨congrArg _ (hl.marker_label.mpr ha),ha⟩

lemma Slot.same (j : Slot M η ω a) (k : Slot M β μ a) : η=β ∧ ω=μ := by
  obtain ⟨N,hN,rfl,rfl,rfl⟩ := j
  obtain ⟨N',hN',rfl,rfl,he⟩ := k
  have hl := hN.relative hN'
  exact ⟨(sig_label hl).mpr he,congrArg _ (hl.marker_label.mpr he)⟩

lemma Sample.contact (j : Sample (inertiaAt M f) τ η e ω ι) (H : Flight M e' D f)
    (ht : τ ∈ D) : ∃ a, Excluded M f τ a := by
  apply (hit_iff (M:=M)).mp
  intro ho
  obtain ⟨_,hb,_⟩ := j.data
  exact j.sharp.ne' (tendsto_nhds_unique hb.residue (bounded_sensor H ht ho))

lemma get_sample (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (h : Excluded M f τ a) :
    ∃ η ω, Slot M η ω a ∧ Sample (inertiaAt M f) τ η (M.energyOf Q V) ω (spinSquare M Q V) := by
  obtain ⟨N,β,hN,ha,hb,hp⟩ := record H ht h
  exact ⟨_,_,⟨N,hN,rfl,rfl,ha⟩,(H.flight.laws _ ht).apart,sig_pos N,β,hb,hp⟩

lemma at_slot (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (h : Excluded M f τ a)
    (k : Slot M η ω a) :
    Sample (inertiaAt M f) τ η (M.energyOf Q V) ω (spinSquare M Q V) := by
  obtain ⟨η',ω',j,hj⟩ := get_sample H ht h
  obtain ⟨rfl,rfl⟩ := k.same j
  exact hj

lemma Sample.identify (j : Sample (inertiaAt M f) τ η e ω ι) (H : MaximalFlight M Q V D f)
    (ht : τ ∈ D) : ∃ μ a, Slot M η μ a ∧ Excluded M f τ a := by
  obtain ⟨a,ha⟩ := j.contact H.flight ht
  obtain ⟨η',μ,k,hk⟩ := get_sample H ht ha
  exact ⟨μ,a,(j.compare hk).1.symm ▸ k,ha⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
