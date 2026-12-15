module

public import ThreeBody.SpaceFlyoutCoulombDiameter

/-! # Compact prefixes and the oscillatory alternative -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Inertia
open Ejection.Cycle (masses)
open Forward (score)
variable {p : ℝ → ℝ} {q d₀ z₀ : ℝ}
open Channel (signature)
variable {N N' : Masses}

open Ejection (diameter)
open Detection (innerRadius outerRadius rho)
local notation "rot" => Ejection.Cycle.next
variable {m m' : Mode}

/-- Arbitrarily large excursions, each followed by a return below the same finite cutoff. -/
def Visits (p : ℝ → ℝ) :=
  ∃ b : ℝ, ∀ R T : ℝ, ∃ s > T, ∃ t > s, R < p s ∧ p t ≤ b

lemma visits_iff (p : ℝ → ℝ) :
    Visits p ↔ ¬Limited p ∧ ¬Tendsto p atTop atTop := by
  constructor
  · rintro ⟨b,h⟩
    constructor
    · rintro ⟨R,hR⟩
      obtain ⟨T,hT⟩ := eventually_atTop.1 hR
      obtain ⟨s,hs,_,_,hh,_⟩ := h R T
      exact hh.not_ge (hT s hs.le)
    intro hd
    obtain ⟨T,hT⟩ := eventually_atTop.1 (hd.eventually (eventually_gt_atTop b))
    obtain ⟨s,hs,t,ht,_,hh⟩ := h b T
    exact (hT t (hs.trans ht).le).not_ge hh
  rintro ⟨hn,hl⟩
  rw [tendsto_atTop] at hl
  obtain ⟨b,hb⟩ := not_forall.mp hl
  refine ⟨b,?_⟩
  intro R T
  obtain ⟨s,hs,h₁⟩ : ∃ s > T, R < p s := by
    by_contra! h
    exact hn ⟨R,(eventually_gt_atTop T).mono h⟩
  obtain ⟨t,ht,h₂⟩ : ∃ t > s, p t < b := by
    by_contra! h
    exact hb ((eventually_gt_atTop s).mono h)
  exact ⟨s,hs,t,ht,h₁,h₂.le⟩

lemma visits_span (M : Masses) (f : ℝ → Triple3) :
    Visits (inertiaAt M f) ↔ Visits (spanAt f) := by
  rw [visits_iff,visits_iff,confined_iff,divergent_iff]

lemma whole (H : Flight M e D f) (hd : Ici 0 ⊆ D) :
    Limited (spanAt f) ↔ ∃ b : ℝ, ∀ t ≥ 0, spanAt f t ≤ b := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨T,hT⟩ := eventually_atTop.1 hc
    have hh : ContinuousOn (spanAt f) (Icc 0 T) := by
      have hf : ContinuousOn f (Icc 0 T) := fun t ht =>
        (H.laws t (hd ht.1)).cont.continuousWithinAt
      unfold spanAt diameter
      fun_prop
    obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    refine ⟨max c b,?_⟩
    intro t ht
    rcases le_total T t with h|h
    · exact le_max_of_le_left (hT t h)
    have hi := hb t ⟨ht,h⟩
    exact le_max_of_le_right ((le_abs_self _).trans hi)
  rintro ⟨b,hb⟩
  exact ⟨b,eventually_atTop.2 ⟨0,hb⟩⟩

theorem negative (H : MaximalFlight M Q V D f) (hd : Ici 0 ⊆ D)
    (h : ¬Tendsto (inertiaAt M f) atTop atTop) : M.energyOf Q V < 0 := by
  by_contra! he
  have j : Forward M (M.energyOf Q V) D f := ⟨Ejection.journey H,hd,he⟩
  apply h
  apply ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp j.unbounded).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact j.rad_sq ht

end Inertia

end Tidal.LongRange

end ThreeBody.Space
