module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownExceptional

/-! # Only sixteen, eighteen, nineteen and twenty can be the least uniform order -/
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

/-- A collision counterexample is equivalent to a solvable system of
real scalar constraints. When a counterexample exists, one exists at
each sufficiently small positive common observation date. -/
theorem fixed_test (M : Masses) (hn : 16≤n) (hu : n≤19) :
    Suffices M n ↔ ¬Exceptional M n := by
  constructor
  · intro h h'
    obtain ⟨_,k⟩ := (h'.occurs hu).exists
    exact k.blocks h
  intro h Q V D f t H ht hb Q' V' D' f' K
  refine ⟨fun hj => ?_,fun he => chart_record (he.record H K) H ht n⟩
  have he : M.energyOf Q V=M.energyOf Q' V' := by
    by_contra hne
    have hc : Conflict M n t := ⟨_,_,_,_,_,_,_,_,H,K,ht,hj.1,hb,hj.2,hne⟩
    exact h (hc.exceptional hn hu)
  exact (sixteen_orbit H K he.symm ht hb).mp ⟨hj.1,hj.2.mono hn⟩

theorem conflict_iff (M : Masses) (hn : 16≤n) (hu : n≤19) :
    ¬Suffices M n ↔ ∀ᶠ t in 𝓝[>] (0:ℝ), Conflict M n t := by
  rw [fixed_test M hn hu,not_not]
  refine ⟨fun h => h.occurs hu,fun h => ?_⟩
  obtain ⟨_,k⟩ := h.exists
  exact k.exceptional hn hu

/-- Order seventeen can never be the least sufficient order for a
fixed list of positive masses and a fixed gravity. -/
theorem no_seventeen (M : Masses) : Suffices M 17 ↔ Suffices M 16 := by
  rw [fixed_test M (by decide : 16≤17) (by decide),fixed_test M le_rfl (by decide : 16≤19)]
  unfold Exceptional
  simp only [admits_seventeen]

lemma Suffices.raise {k : ℕ} (h : Suffices M n) (hk : n≤k) : Suffices M k := by
  intro Q V D f t H ht hb Q' V' D' f' K
  refine ⟨fun hj => ?_,fun he => chart_record (he.record H K) H ht k⟩
  exact (h H ht hb K).mp ⟨hj.1,hj.2.mono hk⟩

/-- Only four least orders can occur. The predicates are exact, with
the true label assignment unknown to the observer. -/
theorem mass_list (M : Masses) :
    (∀ n, Suffices M n ↔ 16≤n) ∨
    (∀ n, Suffices M n ↔ 18≤n) ∨
    (∀ n, Suffices M n ↔ 19≤n) ∨
    (∀ n, Suffices M n ↔ 20≤n) := by
  by_cases ha : Suffices M 16
  · exact Or.inl (fun _ => ⟨necessary,ha.raise⟩)
  have hb := mt (no_seventeen M).mp ha
  by_cases hc : Suffices M 18
  · exact Or.inr (Or.inl (fun _ => ⟨fun h =>
      lt_of_not_ge (fun k => hb (h.raise k)),hc.raise⟩))
  by_cases hd : Suffices M 19
  · exact Or.inr (Or.inr (Or.inl (fun _ => ⟨fun h =>
      lt_of_not_ge (fun k => hc (h.raise k)),hd.raise⟩)))
  exact Or.inr (Or.inr (Or.inr (fun _ => ⟨fun h =>
    lt_of_not_ge (fun k => hd (h.raise k)),suffices_of_twenty M⟩)))

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
