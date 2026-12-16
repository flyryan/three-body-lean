module

public import ThreeBody.SpaceFlyoutCoulombImpactRepeated
public import ThreeBody.SpaceFlyoutCoulombOrbitMass

/-! # Matching the mass calibration from impacts with the periodic calibration -/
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
lemma readable (M : Masses) : Echo.coefficient M ^ 2 = 18 * signature M := by
  rw [Echo.mass_combo,sig_eq]
  ring

lemma comparable (hg : N.G=M.G) (ht : N.total=M.total)
    (hs : √(marker M)=√(marker N)) (hi : signature M=signature N) :
    Echo.Comparable M N := by
  refine ⟨hg.symm,ht.symm,?_,?_⟩
  · rw [←Real.sq_sqrt (Inertia.marker_pos M).le,hs,Real.sq_sqrt (Inertia.marker_pos N).le]
  apply (sq_eq_sq₀ (Echo.coefficient_pos M).le (Echo.coefficient_pos N).le).mp
  rw [readable,hi,readable]

theorem slots (hg : N.G=M.G) (ht : N.total=M.total)
    (hk : Slot N (signature M) (√(marker M)) a) :
    ∃ K, Listed N K ∧ a=K.m₁ ∧ Echo.Comparable M K := by
  obtain ⟨K,hK,hi,hs,rfl⟩ := hk
  have htot : K.total=N.total := by
    rcases hK with rfl|rfl|rfl <;> simp only [Masses.total,masses] <;> ring
  exact ⟨K,hK,rfl,comparable ((listed_gravity hK).trans hg) (htot.trans ht) hs hi⟩

/-- A scalar test on three germs recovers the masses, even if the
competing flight is not known to have any late asymptote. -/
theorem specialize (j : Three (inertiaAt M f) s t u (signature M) e (√(marker M)) ι)
    (H' : MaximalFlight N Q' V' D' f') (hg : N.G=M.G) (ht : N.total=M.total)
    (hd : Echo.Dominant M)
    (hs' : s ∈ D') (ht' : t ∈ D') (hu' : u ∈ D')
    (h₁ : inertiaAt M f =ᶠ[𝓝 s] inertiaAt N f') (h₂ : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N f')
    (h₃ : inertiaAt M f =ᶠ[𝓝 u] inertiaAt N f') :
    e=N.energyOf Q' V' ∧ ι=spinSquare N Q' V' ∧
      ∃ K, Listed N K ∧ Echo.SamePair M K ∧
        Excluded N f' s M.m₁ ∧ Excluded N f' t M.m₁ ∧ Excluded N f' u M.m₁ := by
  obtain ⟨he,hj,a,ha,hsa,hta,hua⟩ :=
    (three H' hs' ht' hu' j.lm j.lr j.mr h₁ h₂ h₃).mp j
  obtain ⟨K,hK,rfl,hc⟩ := slots hg ht ha
  have hpair := hc.dominant hd
  refine ⟨he,hj,K,hK,hpair,?_⟩
  rw [hpair.1]
  exact ⟨hsa,hta,hua⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
