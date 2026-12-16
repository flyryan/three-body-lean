module

public import ThreeBody.SpaceFlyoutCoulombImpactBlend

/-! # Identifying an omitted mass from the singular order alone -/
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
def Pulse (p : ℝ → ℝ) (τ η : ℝ) :=
  0 < η ∧ Tendsto (fun t => (t-τ)^2*sensor p t^3) (𝓝[≠] τ) (𝓝 η)

lemma Pulse.point (j : Pulse (inertiaAt M f) τ η) (H : MaximalFlight M Q V D f) (ht : τ ∈ D) :
    ∃ N, Listed M N ∧ η=signature N ∧ Excluded M f τ N.m₁ := by
  have hr : ¬Sundman.ordinary (f τ) :=
    fun ho => j.1.ne' (tendsto_nhds_unique j.2 (bounded_sensor H.flight ht ho))
  obtain ⟨a,ha⟩ := (hit_iff (M:=M)).mp hr
  obtain ⟨N,_,hl,rfl,hb,_⟩ := record H ht ha
  exact ⟨N,hl,tendsto_nhds_unique j.2 hb.residue,ha⟩

lemma Sample.pulse (j : Sample p τ η e ω ι) : Pulse p τ η := by
  obtain ⟨_,hb,_⟩ := j.data
  exact ⟨j.sharp,hb.residue⟩

lemma Pulse.true_mass (j : Pulse (inertiaAt M f) τ η) (H : MaximalFlight M Q V D f)
    (ht : τ ∈ D) (a : ℝ) :
    Excluded M f τ a ↔ ∃ N, Listed M N ∧ η=signature N ∧ a=N.m₁ := by
  constructor
  · intro h
    obtain ⟨N,_,hl,rfl,hb,_⟩ := record H ht h
    exact ⟨N,hl,tendsto_nhds_unique j.2 hb.residue,rfl⟩
  rintro ⟨N,hN,hg,rfl⟩
  obtain ⟨K,hK,he,hk⟩ := j.point H ht
  rwa [(sig_label (hN.relative hK)).mp (hg.symm.trans he)]

lemma pulse_of (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (h : Excluded M f τ a) :
    ∃ η, Pulse (inertiaAt M f) τ η := by
  obtain ⟨_,_,_,hs⟩ := get_sample H ht h
  exact ⟨_,hs.pulse⟩

lemma Pulse.transport (j : Pulse p τ η) (he : p =ᶠ[𝓝 τ] q) : Pulse q τ η :=
  ⟨j.1,j.2.congr' (((sensor_agrees he).filter_mono nhdsWithin_le_nhds).mono
    fun _ ht => by rw [ht])⟩

/-- The known masses need only be supplied as a multiset. -/
def Ordered (M : Masses) (a b c : ℝ) :=
  ∃ N, Listed M N ∧ a=N.m₁ ∧ ((b=N.m₂ ∧ c=N.m₃) ∨ (b=N.m₃ ∧ c=N.m₂))

lemma listed_gravity (h : Listed M N) : N.G=M.G := by
  rcases h with rfl|rfl|rfl <;> rfl

lemma Ordered.total (h : Ordered M a b c) : M.total=a+b+c := by
  obtain ⟨N,hN,rfl,hh⟩ := h
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hN with rfl|rfl|rfl <;> simp only [Masses.total,masses] <;> ring

lemma Ordered.rot (h : Ordered M a b c) : Ordered M b c a := by
  obtain ⟨N,hN,rfl,hh⟩ := h
  rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨masses N,(hN.relative (Inertia.self M)).relative (Or.inr (Or.inl rfl)),
      rfl,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨masses (masses N),(hN.relative (Inertia.self M)).relative (Or.inr (Or.inr rfl)),
    rfl,Or.inr ⟨rfl,rfl⟩⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
