module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyBuild

/-! # Sharp energy order twelve versus fourteen for equal colliding masses -/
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
namespace PairEnergy
open Fork (Actual)
/-- Classification of the least observed order determining total energy
for known masses and an impact of two equal partners. -/
def Sufficient (M : Masses) (n : ℕ) : Prop :=
  ∀ {Q V Q' V' : Triple3} {D D' : Set ℝ} {f f' : ℝ → Triple3} {s t : ℝ},
    MaximalFlight M Q V D f → MaximalFlight M Q' V' D' f' →
    s∈D → t∈D' → lengthAt f s=0 →
    Jet n (inertiaAt M f) s (inertiaAt M f') t →
    M.energyOf Q V=M.energyOf Q' V'

lemma insufficient (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Ambiguity M n τ) :
    ¬Sufficient M n := by
  intro hs
  obtain ⟨τ,Q,V,P,W,f,g,H,K,_,_,hc,_,_,hlt,hj⟩ := h.exists
  exact hlt.ne' (hs H K (mem_univ _) (mem_univ _) hc hj)

theorem eleven (same : M.m₂=M.m₃) (hn : n≤11) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Ambiguity M n τ := by
  have hG := M.grav
  have hm := M.h₁
  obtain ⟨a,ha,hc⟩ := positive_cube (show 0<54*(M.G*M.m₁)/5 by positivity)
  exact build same (by norm_num : (1:ℝ)^2≤1) ha (by linarith only [hc]) (Or.inl hn)

theorem thirteen (same : M.m₂=M.m₃) (hn : n≤13)
    (heavy : 11*(M.m₂+M.m₃)<M.m₁) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Ambiguity M n τ := by
  let z := (M.m₁-11*(M.m₂+M.m₃))/(18*M.m₁)
  have hm := M.h₁
  have hp : 0<z := div_pos (sub_pos.mpr heavy) (by positivity)
  have hz : z≤1 := by
    unfold z
    rw [div_le_iff₀ (by positivity : 0<18*M.m₁)]
    linarith only [hm,M.h₂,M.h₃]
  have hG := M.grav
  obtain ⟨a,ha,hc⟩ := positive_cube (show 0<54*(M.G*M.m₁)*z/5 by positivity)
  apply build same ((Real.sq_sqrt hp.le).trans_le hz) ha
  · rw [Real.sq_sqrt hp.le,hc]
    ring
  refine Or.inr ⟨hn,?_⟩
  rw [Real.sq_sqrt hp.le]
  have hu : 18*M.m₁*z=M.m₁-11*(M.m₂+M.m₃) :=
    mul_div_cancel₀ _ (by positivity)
  unfold Masses.total
  linear_combination M.G*hu

theorem sharp (same : M.m₂=M.m₃) :
    Sufficient M n ↔ 14≤n ∨ (12≤n ∧ M.m₁≤11*(M.m₂+M.m₃)) := by
  constructor
  · intro hs
    by_cases h₁₄ : 14≤n
    · exact Or.inl h₁₄
    right
    constructor
    · by_contra! h
      exact insufficient (eleven same (by omega : n≤11)) hs
    by_contra! h
    exact insufficient (thirteen same (by omega : n≤13) h) hs
  intro h Q V P W D D' f g s t H K hs ht hb hjet
  rcases h with h₁₄|⟨h₁₂,hw⟩
  · exact (hjet.mono h₁₄).equal_pair_energy H K hs ht hb same
  exact (hjet.mono h₁₂).equal_pair_twelve H K hs ht hb same hw

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
