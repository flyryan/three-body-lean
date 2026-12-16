module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownScale
public import ThreeBody.SpaceFlyoutCoulombImpactAlternativesLabels

/-! # Paired physical readings with no energy measurement -/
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

/-- The three extra scalar readings, in the cubic-root time chart.
The nineteenth coefficient is unused. -/
def Extra (p : ℝ → ℝ) (s : ℝ) (q : ℝ → ℝ) (t : ℝ) : Prop :=
  term (chart p s) 17=term (chart q t) 17 ∧
  term (chart p s) 18=term (chart q t) 18 ∧
  term (chart p s) 20=term (chart q t) 20

lemma extra_jet (h : Jet 20 p s q t) : Extra p s q t := by
  have hx := (term_jet _ _ _ _ _).mp h
  exact ⟨hx 17 (by decide),hx 18 (by decide),hx 20 le_rfl⟩

/-- Package the physical series with its scale and energy. -/
structure Reads (M : Masses) (R ℓ e : ℝ) (p : ℝ → ℝ) (s : ℝ) (i : Data) : Prop where
  possible : Lift.Possible i
  scale : Lift.ScaleFor i M R ℓ
  energy : Lift.energy i=e
  exact_row : ∀ n≤20, term (chart p s) n=i.coefficient n

lemma available (H : MaximalFlight M Q V D f)
    (hs : s∈D) (hb : lengthAt f s=0) (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) :
    ∃ i, Reads M ‖jacobi M f s‖ ℓ (M.energyOf Q V) (inertiaAt M f) s i := by
  obtain ⟨_,j⟩ := (Site.mk H.flight hs hb).sight
  obtain ⟨hi,hu,he,_,hr⟩ := Lift.recover j H hl hk
  exact ⟨_,hi,hu,he,hr⟩

theorem compare {R R' : ℝ} {i j : Data}
    (hi : Reads M R ℓ e p s i) (hj : Reads M R' ℓ e' q t j) (h : Jet 16 p s q t)
    (he : e≠e') : Outlier M ∧ i.z^2+j.z^2<1/18 ∧ ¬Extra p s q t := by
  have hne : Lift.energy i≠Lift.energy j := by rwa [hi.energy,hj.energy]
  have hc : ∀ n≤16, i.coefficient n=j.coefficient n := by
    intro n hn
    have hk : n≤20 := by omega
    rw [←hi.exact_row _ hk,←hj.exact_row _ hk]
    exact (term_jet _ _ _ _ _).mp h n hn
  have hm := matching hi.possible hj.possible hi.scale hj.scale hc
  have h₁₂ : i.c12=j.c12 := hc 12 (by decide)
  have h₁₄ : i.c14=j.c14 := hc 14 (by decide)
  have h₁₆ : i.c16=j.c16 := hc 16 le_rfl
  obtain ⟨ho,ha⟩ := hm.strict hi.scale h₁₂ h₁₄ h₁₆ hne
  refine ⟨ho,ha,?_⟩
  rintro ⟨h₁₇,h₁₈,h₂₀⟩
  rw [hi.exact_row 17 (by decide),hj.exact_row 17 (by decide)] at h₁₇
  rw [hi.exact_row 18 (by decide),hj.exact_row 18 (by decide)] at h₁₈
  rw [hi.exact_row 20 le_rfl,hj.exact_row 20 le_rfl] at h₂₀
  exact hne (hm.identify h₁₂ h₁₄ (hc 15 (by decide)) h₁₆ h₁₇ h₁₈ h₂₀)

theorem paired (H : MaximalFlight M Q V D f)
    (K : MaximalFlight M Q' V' D' f') (hs : s∈D) (ht : t∈D')
    (hb : lengthAt f s=0)
    (h : Jet 16 (inertiaAt M f) s (inertiaAt M f') t) (he : M.energyOf Q V≠M.energyOf Q' V') :
    Outlier M ∧ ¬Extra (inertiaAt M f) s (inertiaAt M f') t := by
  obtain ⟨_,_,g,hr,hg⟩ := (h.mono (by decide : 4≤16)).relocate
    (Site.mk H.flight hs hb) K ht (recordAt H (regular_launch H) hs)
    (recordAt K (regular_launch K) ht)
  obtain ⟨L,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  rw [hr.inertia] at h ⊢
  rw [hr.energy] at he
  obtain ⟨_,hi⟩ := available H hs hb hL cL
  obtain ⟨_,hj⟩ := available (hr.maximal K) ht hg hL cL
  obtain ⟨ho,_,hu⟩ := compare hi hj h he
  exact ⟨ho,hu⟩

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
