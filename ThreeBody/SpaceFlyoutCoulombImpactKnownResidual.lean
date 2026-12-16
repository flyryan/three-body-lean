module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownElastic

/-! # The exact rational test for a tie through order nineteen. -/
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
open Narrow
variable {k : ℝ} {d₀ : Frame}

lemma Ledger.locate (l : Ledger d₀ k r t) (z : Room k r t) (hk : 0<k) :
    Location d₀ (quotient k r t) t (k*t) :=
  ⟨l.skew,by rw [l.mix]; ring,l.spread.trans (square k r t),z.time,
    (l.levels z.time z.early hk).r12⟩

theorem Ledger.still_iff (l : Ledger d₀ k r t) (z : Room k r t) (hk : 0<k) :
    d₀.eq18=0 ↔ residual k r t=0 := by
  rw [(l.locate z hk).eliminate18 (l.levels z.time z.early hk).r16]
  simp only [form,l.quiet.1,l.quiet.2,mul_zero,add_zero,residual,l.center]

theorem Room.last (j : Room (curvature M) (offset M) t) (hk : 1<curvature M)
    (he : residual (curvature M) (offset M) t=0) : Admits M 19 := by
  obtain ⟨L,hL,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  have l := j.ledger L
  have z := l.levels j.time j.early (curvature_pos M)
  have hs := (l.still_iff j (curvature_pos M)).mpr he
  have h₁ : (seed M L t).Levels 18 :=
    ⟨z.r12,z.r14,z.r15,z.r16,fun _ => z.r17 le_rfl,fun _ => hs,by omega⟩
  exact ⟨_,(j.standard hL hk hc).toFits,h₁.stopped rfl rfl⟩

/-- Exactly when the nineteenth coefficient may fail to give uniqueness.
The additional constraint is a single rational-function equality. -/
theorem last_iff (M : Masses) :
    Admits M 19 ↔ 1 < curvature M ∧ ∃ t, Room (curvature M) (offset M) t ∧
      residual (curvature M) (offset M) t=0 := by
  constructor
  · intro h
    obtain ⟨L,hL,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
    obtain ⟨d,j,l⟩ := h.standard hL hc
    have hu := (required j l (by decide)).root
    exact ⟨(bent M).mpr (j.unequal l),_,room j l,hu.resolve_right (fun b => lt_irrefl _ b.1)⟩
  rintro ⟨hk,t,h,h₀⟩
  exact h.last hk h₀

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
