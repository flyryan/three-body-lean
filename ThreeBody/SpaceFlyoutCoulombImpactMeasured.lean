module

public import ThreeBody.SpaceFlyoutCoulombImpactTransfer

/-! # Consequences of coincident numbers without a common time origin -/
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
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection (radialSpeed weight)
variable {z₁ z₂ : ℝ}


/-- Compare one observation on the first system with one on a second
system. No trace equality on an interval is required. -/
theorem Rigid.measured (j : Rigid p τ M e h ι a)
    (H : MaximalFlight N Q V D f) (ht : t ∈ D) (hg : N.G=M.G)
    (hw : Matches p τ (inertiaAt N f) t) :
    N.energyOf Q V=e ∧ spinSquare N Q V=ι ∧ Excluded N f t M.m₁ ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K ∧ Fingerprint p τ K e h ι a := by
  obtain ⟨he,hj,hd,K,hl,hs,hk⟩ := (hw.rigid j).identify H ht EventuallyEq.rfl hg
  exact ⟨he,hj,hd,K,hl,hs,hw.symm.fingerprint hk⟩

/-- An arbitrary comparison time, even before launch. -/
theorem read_twins (H : MaximalFlight M Q V D f) (ho : Outcome D f)
    (hc : Contacts f) (hm : M.m₂=M.m₃) :
    ∀ᶠ s in atTop, lengthAt f s=0 →
      ∀ {N : Masses} {P Z : Triple3} {I : Set ℝ} {g : ℝ → Triple3} {t : ℝ},
        MaximalFlight N P Z I g → t ∈ I → N.G=M.G →
        Matches (inertiaAt M f) s (inertiaAt N g) t →
        N.energyOf P Z=M.energyOf Q V ∧ spinSquare N P Z=spinSquare M Q V ∧
        Excluded N g t M.m₁ ∧ ∃ K, Listed N K ∧ Echo.SamePair M K := by
  filter_upwards [recurrent_rigid H ho hc hm] with s hs
  intro hz N P Z I g t H' hi hg hw
  obtain ⟨_,j⟩ := hs hz
  obtain ⟨he,hj,hexc,K,hK,hp,_⟩ := j.measured H' hi hg hw
  exact ⟨he,hj,hexc,K,hK,hp⟩

lemma packet (H : MaximalFlight M Q V D f) (hs : s∈D) (hz : lengthAt f s=0) :
    ∃! z : Imprint, z.read (inertiaAt M f) s := by
  obtain ⟨_,_,k⟩ := direct_print H hs (Site.mk H.flight hs hz).same
  exact k.read

lemma same_packet (H : MaximalFlight M Q V D f) (hs : s∈D) (hz : lengthAt f s=0)
    (he : inertiaAt M f =ᶠ[𝓝 s] q) : Matches (inertiaAt M f) s q s := by
  obtain ⟨z,hz',_⟩ := packet H hs hz
  exact ⟨z,hz',Imprint.transport hz' he⟩

lemma packet_hit (H : MaximalFlight M Q V D f) (H' : MaximalFlight N Q' V' D' f')
    (hs : s∈D) (ht : t∈D') (hz : lengthAt f s=0)
    (hw : Matches (inertiaAt M f) s (inertiaAt N f') t) : ¬Sundman.ordinary (f' t) := by
  have j := direct_fit H hs (Site.mk H.flight hs hz).same
  obtain ⟨_,_,_,ha⟩ := (hw.pulse j.sample.pulse).point H' ht
  rw [labels_split]
  rcases ha with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact Or.inl (collision_gap h)
  · exact Or.inr (Or.inl (collision_gap h))
  exact Or.inr (Or.inr (collision_gap h))

end Impact

end Tidal.LongRange

end ThreeBody.Space
