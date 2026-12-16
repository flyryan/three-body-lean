module

public import ThreeBody.SpaceFlyoutCoulombImpactRunCross

/-! # Monotone departure in a direction of increasing acceleration -/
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
lemma outward (ht : 0 ≤ t) (hp : ContinuousOn p (Icc 0 t))
    (hq : ContinuousOn q (Icc 0 t)) (hp₀ : p 0 = 0) (hq₀ : 0 < q 0)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt p (q s) s)
    (hv : ∀ s ∈ Ioo 0 t, 0 ≤ p s → ∃ v, HasDerivAt q v s ∧ 0 ≤ v) :
    q 0*t ≤ p t := by
  have hpos : ∀ s ∈ Ioo 0 t, 0 ≤ p s := by
    have hb : ¬ ∃ s ∈ Icc 0 t, q s ≤ 0 := by
      intro h
      obtain ⟨u,⟨hu,hut⟩,huq,hs⟩ := first_bad hq hq₀ h
      apply huq.not_gt
      refine hq₀.trans_le (positive_integral hu.le
        (hq.mono (Icc_subset_Icc_right hut)) ?_)
      rintro s ⟨hs₀,hsu⟩
      have hst := hsu.le.trans hut
      apply hv _ ⟨hs₀,hsu.trans_le hut⟩
      apply hp₀.ge.trans
      apply positive_integral hs₀.le (hp.mono (Icc_subset_Icc_right hst))
      intro v hvs
      exact ⟨_,hd v ⟨hvs.1,hvs.2.trans_le hst⟩,(hs v ⟨hvs.1.le,hvs.2.trans hsu⟩).le⟩
    intro s hs
    apply hp₀.ge.trans
    apply positive_integral hs.1.le (hp.mono (Icc_subset_Icc_right hs.2.le))
    intro u hu
    have hut : u ∈ Ioo 0 t := ⟨hu.1,hu.2.trans hs.2⟩
    exact ⟨_,hd _ hut,le_of_not_gt fun h => hb ⟨u,Ioo_subset_Icc_self hut,h.le⟩⟩
  refine (show q 0*t = p 0+q 0*t by rw [hp₀,zero_add]).trans_le (lower ht hp hd ?_)
  intro s hs
  apply positive_integral hs.1.le (hq.mono (Icc_subset_Icc_right hs.2.le))
  intro u hu
  have hut : u ∈ Ioo 0 t := ⟨hu.1,hu.2.trans hs.2⟩
  exact hv _ hut (hpos _ hut)

lemma inward (ht : 0 ≤ t) (hp : ContinuousOn p (Icc 0 t))
    (hq : ContinuousOn q (Icc 0 t)) (hq₀ : q 0=0)
    (hd : ∀ s ∈ Ioo 0 t, HasDerivAt p (q s) s)
    (hv : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt q v s ∧ v ≤ 0) :
    p t ≤ p 0 := by
  suffices -p 0 ≤ -p t from neg_le_neg_iff.mp this
  apply positive_integral ht hp.neg
  intro s hs
  refine ⟨_,(hd s hs).neg,?_⟩
  have h : -q 0 ≤ -q s := by
    apply positive_integral hs.1.le (hq.neg.mono (Icc_subset_Icc_right hs.2.le))
    intro u hu
    obtain ⟨_,h₁,h₂⟩ := hv u ⟨hu.1,hu.2.trans hs.2⟩
    exact ⟨_,h₁.neg,neg_nonneg.mpr h₂⟩
  simpa only [hq₀,neg_zero] using h

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
