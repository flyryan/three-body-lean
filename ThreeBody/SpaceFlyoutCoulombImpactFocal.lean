module

public import ThreeBody.SpaceFlyoutCoulombImpactComplete

/-! # The binary state in centered coordinates, at a freely chosen epoch -/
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

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}

lemma spectator_centered (M : Masses) (f : ℝ → Triple3) (t : ℝ) :
    (Space.offset M f t).1=((M.m₂+M.m₃)/M.total) • jacobi M f t := by
  have hm := M.total_pos
  have hp := add_pos M.h₂ M.h₃
  rw [jacobi,Ejection.centered_offset,smul_smul,
    show (M.m₂+M.m₃)/M.total*(M.total/(M.m₂+M.m₃))=1 by field_simp,one_smul]
  rfl

lemma Sight.binary_data (j : Sight M e D f t d) (L : Follows M e D f z) :
    r₂ (focus M e z t 0)=0 ∧
    pos M (focus M e z t 0)=Space.centered M (f t) ∧
    (vel M (focus M e z t 0)).1=((M.m₂+M.m₃)/M.total) • deriv (jacobi M f) t ∧
    Space.ray (focus M e z t 0).2.2.1=d := by
  have hz := focus_seen L j.here
  have h := j.flight.relative.law t j.here
  have hp : pos M (focus M e z t 0)=Space.centered M (f t) := hz.agrees h.cont
  have h₀ : r₂ (focus M e z t 0)=0 := by
    rw [←(hz.run.valid 0).equal₂,hp]
    change (f t).2.1 - M.center (f t) = (f t).2.2 - M.center (f t)
    rw [j.same]
  obtain ⟨hv,hr⟩ := hz.data₂ h h₀
  refine ⟨h₀,hp,?_,?_⟩
  · rw [hv]
    have hx := (Ejection.spectator_diff j.law j.separate).hasDerivAt
    apply HasDerivAt.deriv
    simp_rw [spectator_centered]
    exact hx.const_smul ((M.m₂+M.m₃)/M.total)
  apply tendsto_nhds_unique hr
  simp only [Space.offset,Space.centered,Prod.snd_sub,Prod.fst_sub,sub_sub_sub_cancel_right]
  exact j.ray

theorem Sight.focus_match (j : Sight M e D f s d) (k : Sight M e D' f' t d)
    (L : Follows M e D f z) (L' : Follows M e D' f' z')
    (hp : jacobi M f s=jacobi M f' t)
    (hv : deriv (jacobi M f) s=deriv (jacobi M f') t) :
    Space.Match M e (focus M e z s) (focus M e z' t) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := j.binary_data L
  obtain ⟨_,k₁,k₂,k₃⟩ := k.binary_data L'
  have A := L.run.focused s
  have B := L'.run.focused t
  apply A.related B
  apply (A.valid 0).contact₂_turns (B.valid 0) (A.full 0).1 h₀
  · rw [h₁,k₁,centered_match,show pair (f s)=0 from norm_eq_zero.mp j.zero,
      show pair (f' t)=0 from norm_eq_zero.mp k.zero]
    exact ⟨rfl,hp⟩
  · rw [h₂,k₂,hv]
  rw [h₃,k₃]

end Impact

end Tidal.LongRange

end ThreeBody.Space
