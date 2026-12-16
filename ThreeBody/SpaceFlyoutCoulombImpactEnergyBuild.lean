module

public import ThreeBody.SpaceFlyoutCoulombImpactEnergyTie

/-! # Distinct positive energies at simultaneous first contacts -/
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
/-- Both elapsed-time charts describe first contacts of globally defined
regularized solutions. Their total energies are positive and distinct. -/
def Ambiguity (M : Masses) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ (Q V Q' V' : Triple3) (f f' : ℝ → Triple3),
    MaximalFlight M Q V univ f ∧ MaximalFlight M Q' V' univ f' ∧
    0<τ ∧ (∀ t∈Ico 0 τ, Sundman.ordinary (f t) ∧ Sundman.ordinary (f' t)) ∧
    lengthAt f τ=0 ∧ lengthAt f' τ=0 ∧
    0<M.energyOf Q' V' ∧ M.energyOf Q' V'<M.energyOf Q V ∧
    Jet n (inertiaAt M f) τ (inertiaAt M f') τ

theorem build (same : M.m₂=M.m₃) (hb : b^2≤1)
    (ha : 0<a) (hc : 5*a^3=54*(M.G*M.m₁)*b^2)
    (extra : n≤11 ∨ (n≤13 ∧ 11*(M.G*M.total)+18*(M.G*M.m₁)*b^2=12*(M.G*M.m₁))) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Ambiguity M n τ := by
  obtain ⟨L,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  let v := 2*(M.G*M.total+1)
  let v' := v+2*(innerMass M*L^2)*a/outerMass M
  have hμ := inner_pos M
  have hν := outer_pos M
  have hv : 0<v := by have := M.grav; have := M.total_pos;unfold v;positivity
  have hv' : 0<v' := by unfold v';positivity
  have hm : outerMass M*(v'-v)=2*(innerMass M*L^2)*a := shifted M L a v
  filter_upwards [produce M L a hv hb,produce M L (-a) hv' (by norm_num : (0:ℝ)^2≤1)]
    with τ h₁ h₂
  obtain ⟨Q,V,f,j⟩ := h₁
  obtain ⟨P,W,g,k⟩ := h₂
  refine ⟨Q,V,P,W,f,g,j.maximal,k.maximal,j.positive,
    fun t ht => ⟨(j.before t ht).2,(k.before t ht).2⟩,j.sight.zero,k.sight.zero,?_,?_,?_⟩
  · rw [k.total,budget]
    have hs : outerMass M*(v/2-M.G*M.total)=outerMass M := by unfold v;ring
    linarith only [hs,hm,hν,mul_pos (mul_pos hμ (pow_pos hL 2)) ha]
  · rw [j.total,k.total]
    apply sub_pos.mp
    unfold budget
    rw [difference hm]
    positivity
  have u := at_stage same j hv cL
  have w := at_stage same k hv' cL
  rw [term_jet]
  intro m hmn
  rcases extra with he|⟨he,hh⟩
  · exact lower u w hm hc m (hmn.trans he)
  exact last u w hm hc hh m (hmn.trans he)

end PairEnergy

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
