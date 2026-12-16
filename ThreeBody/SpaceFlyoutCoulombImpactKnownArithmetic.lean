module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownLifted

/-! # Exact order at any fixed masses from one univariate equation. -/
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

namespace Locator

theorem moving_iff (M : Masses) :
    Admits M 18 ↔ 1 < curvature M ∧ ∃ t, Room (curvature M) (offset M) t ∧
      (residual (curvature M) (offset M) t=0 ∨ Mobile (curvature M) (offset M) t) := by
  constructor
  · intro h
    obtain ⟨_,hp,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
    obtain ⟨d,j,l⟩ := h.standard hp hc
    exact ⟨(bent M).mpr (j.unequal l),_,room j l,or_iff_not_imp_left.mpr (mobile_of_level j l)⟩
  rintro ⟨hk,t,h,h₀|h₀⟩
  · obtain ⟨d,j,l⟩ := h.last hk h₀
    exact ⟨d,j,l.lower (by decide)⟩
  exact h₀.make h hk

/-- Pointwise arithmetic, with real divisions totalized at zero. -/
def barrierTest (n : ℕ) (k r t : ℝ) : Prop :=
  1<k ∧ Room k r t ∧
    (n≤17 ∨ residual k r t=0 ∨ (n=18 ∧ Mobile k r t))

theorem barrier_iff (M : Masses) (hn : 16≤n) (hu : n≤19) :
    Admits M n ↔ ∃ t, barrierTest n (curvature M) (offset M) t := by
  interval_cases n
  · rw [admits_seventeen,early_iff]
    simp [barrierTest,exists_and_left]
  · rw [early_iff]
    simp [barrierTest,exists_and_left]
  · rw [moving_iff]
    simp [barrierTest,exists_and_left]
  · rw [last_iff]
    simp [barrierTest,exists_and_left]

lemma Room.root {k : ℝ} (h : Room k r t) (hk : 0<k) (hr : 0<r) :
    t ∈ candidates k r := by
  rw [root_iff hr,←scale_formula k r t (det_pos h.time h.early hk).ne',h.equation,zero_mul]

theorem failed (M : Masses) (hn : 16≤n) (hu : n≤19) :
    Admits M n ↔ ∃ t ∈ candidates (curvature M) (offset M),
      barrierTest n (curvature M) (offset M) t := by
  rw [barrier_iff M hn hu]
  exact ⟨fun ⟨t,h⟩ => ⟨t,h.2.1.root (curvature_pos M) (offset_pos M),h⟩,
    fun ⟨t,_,h⟩ => ⟨t,h⟩⟩

/-- A complete sign test using only rational operations at ≤ 10 real
roots. All mass dependence is through two dimensionless ratios.
The test quantifies over no motion, energy, scale, or orientation. -/
theorem rational_test (M : Masses) (n : ℕ) :
    Suffices M n ↔ 16≤n ∧ (20≤n ∨
      ∀ t ∈ candidates (curvature (heaviest M)) (offset (heaviest M)),
        ¬barrierTest n (curvature (heaviest M)) (offset (heaviest M)) t) := by
  by_cases hn : 16≤n
  · by_cases hu : 20≤n
    · exact iff_of_true (suffices_of_twenty _ hu) ⟨hn,Or.inl hu⟩
    obtain ⟨ha,hb⟩ := heaviest_first M
    have h : n≤19 := by omega
    rw [←reorder M n,first_mass ha hb hn h,failed (heaviest M) hn h,
      and_iff_right hn,or_iff_right hu]
    push Not
    rfl
  exact iff_of_false (fun h => hn (necessary h)) (fun h => hn h.1)

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
