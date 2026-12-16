module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownBands

/-! # A scale-free finite interval test excluding persistent ties. -/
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

def reject (n : ℕ) (k r t : Band) : Bool :=
  let a := bMean k r t
  let b := bRatio k r t
  let D := k*t
  (bdet k t).above && ((bScale k r t).misses ||
    ((bP8 a b t D).misses && (decide (19≤n) ||
     (bP4 a b t*bP7 a b t D-bP5 a b t*bP6 a b t D).misses)))

variable {k : ℝ}

lemma Required.survives (h : Required n k r t) :
    Band.Survives (reject n) k r t := by
  intro k₀ r₀ t₀ hk hr ht
  unfold reject
  apply Band.not_both
  intro h₀
  have hd : 0 < (bdet k₀ t₀).lo := of_decide_eq_true h₀
  have ha := near_mean hk hr ht hd
  have hb := near_ratio hk hr ht hd
  have hD := Band.mul hk ht
  apply Bool.or_eq_false_iff.mpr
  refine ⟨Band.not_miss (near_scale hk hr ht hd) h.scale,?_⟩
  rcases h.root with hs|⟨hn,he⟩
  · rw [Band.not_miss (nearP8 ha hb ht hD) hs]
    rfl
  have hm := Band.sub (Band.mul (nearP4 ha hb ht) (nearP7 ha hb ht hD))
    (Band.mul (nearP5 ha hb ht) (nearP6 ha hb ht hD))
  rw [decide_eq_false hn.not_ge,Band.not_miss hm he]
  simp

def domain : Band := ⟨0,17592186044416⟩

theorem not_admitted {k₀ r₀ : Band} (hk : k₀.contains (curvature M))
    (hr : r₀.contains (offset M)) (hn : 18≤n)
    (hc : Band.Clear (reject n) k₀ r₀ domain) : ¬Admits M n := by
  intro h
  obtain ⟨L,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  obtain ⟨d₀,j,l⟩ := h.standard hL cL
  obtain ⟨hp,hu,_⟩ := j.location l
  exact hc (required j l hn).survives hk hr
    (Band.domain hp.le (hu.le.trans (by norm_num [Band.unit])))

end Locator

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
