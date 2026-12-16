module

public import ThreeBody.SpaceFlyoutCoulombImpactTwoSystems
public import ThreeBody.SpatialPositiveThreshold
public import ThreeBody.SpaceFlyoutRepeated
public import ThreeBody.SpatialBurrauReverse

/-! # A one-dimensional comparison for the first loss of order -/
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
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
lemma first_bad (hc : ContinuousOn p (Icc 0 t))
    (h₀ : 0 < p 0) (hn : ∃ u ∈ Icc 0 t, p u ≤ 0) :
    ∃ u ∈ Ioc 0 t, p u ≤ 0 ∧ ∀ s ∈ Ico 0 u, 0 < p s := by
  have hs := isClosed_Icc.isClosed_le hc (continuousOn_const (c:=(0:ℝ)))
  have hk := (show IsCompact (Icc 0 t) from isCompact_Icc).inter_right hs
  obtain ⟨a,⟨⟨ha,hat⟩,_,hp⟩,hm⟩ := hk.exists_isLeast (by
    obtain ⟨u,hu,h⟩ := hn
    exact ⟨u,hu,hu,h⟩)
  refine ⟨a,⟨lt_of_le_of_ne ha ?_,hat⟩,hp,?_⟩
  · intro h
    exact h₀.not_ge (h.symm ▸ hp)
  rintro u ⟨hu,hb⟩
  by_contra! hh
  have hi : u ∈ Icc 0 t := ⟨hu,hb.le.trans hat⟩
  exact hb.not_ge (hm ⟨hi,hi,hh⟩)

lemma positive_integral (ht : 0 ≤ t) (hc : ContinuousOn p (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt p v s ∧ 0 ≤ v) : p 0 ≤ p t := by
  have hm : MonotoneOn p (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun s hs => (hd s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro s hs
    obtain ⟨v,hv,h⟩ := hd _ hs
    rwa [hv.deriv]
  exact hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

lemma lower (ht : 0 ≤ t) (hc : ContinuousOn p (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt p (q s) s)
    (hq : ∀ s ∈ Ioo 0 t, a ≤ q s) : p 0+a*t ≤ p t := by
  have h := positive_integral (p:=fun s => p s-a*s) ht
    (hc.sub (continuousOn_const.mul continuousOn_id)) (by
      intro s hs
      refine ⟨_,(hd s hs).sub ((hasDerivAt_id' s).const_mul a),?_⟩
      rw [mul_one]
      exact sub_nonneg.mpr (hq s hs))
  linarith only [h]

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
