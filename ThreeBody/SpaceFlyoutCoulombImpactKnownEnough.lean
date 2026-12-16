module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownEarly
public import ThreeBody.SpaceFlyoutCoulombImpactKnownNineteen

/-! # Closed-interval estimates for the kinematic and velocity tests. -/
@[expose] public section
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

def bPace (k r t : Band) :=
  bP3 (bMean k r t) (bRatio k r t) t (k*t) / 7082460

def bLoadSq (k r t : Band) :=
  (1+r/11)^2*(k*t-t)^2 * bMean k r t * t * bRatio k r t

def enough (k r t : Band) :=
  (bdet k t).above && (bMean k r t).above && (bRatio k r t).above &&
  (1-36*(bMean k r t+t*bRatio k r t)).above &&
  (bPace k r t).above && ((bPace k r t)^2-bLoadSq k r t).above

variable {k : ℝ} {k₀ r₀ t₀ : Band} (hk : k₀.contains k)
  (hr : r₀.contains r) (ht : t₀.contains t)

lemma above {b₀ : Band} (h : b₀.contains a) (hc : b₀.above=true) : 0<a :=
  lt_of_not_ge (fun hn => Bool.noConfusion (hc.symm.trans (Band.not_above h hn)))

lemma below {b₀ : Band} (h : b₀.contains a) (hc : b₀.below=true) : a<0 :=
  lt_of_not_ge (fun hn => Bool.noConfusion (hc.symm.trans (Band.not_below h hn)))

include hk hr ht

lemma near_pace (hd : 0 < (bdet k₀ t₀).lo) :
    (bPace k₀ r₀ t₀).contains (pace k r t) :=
  Band.div (nearP3 (near_mean hk hr ht hd) (near_ratio hk hr ht hd) ht (Band.mul hk ht))
    (Band.num 7082460) (by decide +kernel)

lemma near_load (hd : 0 < (bdet k₀ t₀).lo) :
    (bLoadSq k₀ r₀ t₀).contains (loadSq k r t) := by
  have hd₀ := Band.div hr (Band.num 11) (by decide +kernel)
  exact Band.mul (Band.mul (Band.mul (Band.mul
    (Band.pow (Band.add Band.one hd₀) 2) (Band.pow (Band.sub (Band.mul hk ht) ht) 2))
    (near_mean hk hr ht hd)) ht) (near_ratio hk hr ht hd)

theorem room_of_checks (hp : 0<t) (hu : t<1/16) (hs : scaleError k r t=0)
    (h : enough k₀ r₀ t₀=true) : Room k r t := by
  simp only [enough,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hd,ha⟩,hb⟩,hc⟩,hl⟩,hv⟩ := h
  have h₀ : 0 < (bdet k₀ t₀).lo := of_decide_eq_true hd
  have h₁ := near_mean hk hr ht h₀
  have h₂ := near_ratio hk hr ht h₀
  have h₃ := near_pace hk hr ht h₀
  refine ⟨hp,hu,above h₁ ha,above h₂ hb,?_,hs,(above h₃ hl).le,?_⟩
  · have he := above (Band.sub Band.one (Band.mul (Band.num 36)
      (Band.add h₁ (Band.mul ht h₂)))) hc
    rw [square]
    linarith only [he]
  exact (sub_pos.mp (above (Band.sub (Band.pow h₃ 2) (near_load hk hr ht h₀)) hv)).le

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
