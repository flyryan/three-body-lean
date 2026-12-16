module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMobility

/-! # Completing the converse for the nonstationary branch. -/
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
variable {d₀ : Frame} {k : ℝ}

lemma power_exact (h : 0<demand k r t) :
    residual k r t+demand k r t*turnCoeff k r t=0 := by
  have hc : turnCoeff k r t≠0 := by
    intro he
    simp [demand,he] at h
  rw [demand,div_mul_cancel₀ _ hc]
  ring

theorem Mobile.make (h : Mobile (curvature M) (offset M) t)
    (z₀ : Room (curvature M) (offset M) t) (hk : 1<curvature M) :
    Admits M 18 := by
  obtain ⟨L,hL,hc⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  let d₀ := seed M L t
  have j := z₀.standard hL hk hc
  have l := z₀.ledger L
  have hp := curvature_pos M
  let b := √(demand (curvature M) (offset M) t/d₀.tau)
  have hv : d₀.tau*b^2=demand (curvature M) (offset M) t := by
    unfold b
    rw [Real.sq_sqrt (div_pos h.positive j.valid.tpos).le,mul_div_cancel₀ _ j.valid.tpos.ne']
  have hs := l.aligned_rows z₀ hp j.valid h.align b
  refine ⟨d₀.move b,l.moved j.valid z₀ hp j.toFits b ?_,
    hs.r12,hs.r14,hs.r15,hs.r16,fun _ => hs.r17 le_rfl,fun _ => ?_,by omega⟩
  · rw [hv]
    exact h.possible
  rw [l.at18 z₀ hp,hv]
  exact power_exact h.positive

theorem mobile_of_level (j : Standard M ℓ d₀) (l : d₀.Levels 18)
    (hx : residual (curvature M) (offset M) (-d₀.m)≠0) :
    Mobile (curvature M) (offset M) (-d₀.m) := by
  have z₀ := room j l
  have r₀ := z₀.ledger ℓ
  rw [j.origin l] at r₀
  have hg := curvature_pos M
  have hv := j.toFits.normal.valid
  have he := (r₀.at18 z₀ hg d₀.p).mp (by rw [Frame.restore j.valid l (by decide),l.r18 le_rfl])
  have ht : demand (curvature M) (offset M) (-d₀.m)=d₀.normal.tau*d₀.p^2 := by
    unfold demand
    apply (div_eq_iff _).mpr
    · linarith only [he]
    intro hj
    rw [hj,mul_zero,add_zero] at he
    exact hx he
  refine ⟨((required j l le_rfl).root.resolve_left hx).2,?_,?_⟩
  · rw [ht]
    apply mul_pos hv.tpos
    apply sq_pos_of_ne_zero
    intro hb
    simp only [hb,zero_pow (by decide : 2≠0),mul_zero,zero_mul,add_zero] at he
    exact hx he
  rw [ht,r₀.both hv z₀ hg,Frame.restore j.valid l (by decide)]
  exact ⟨j.first,j.other⟩

end Locator

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
