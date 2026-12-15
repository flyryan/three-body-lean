module

public import ThreeBody.SpaceFlyoutCoulombAmbiguity
public import ThreeBody.SpaceFlyoutDiameter

/-! # At negative energy divergence of inertia singles out a persistent bounded pair -/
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

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
structure Remote (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  law : Flight M e D f
  full : Ici 0 ⊆ D
  short : Short M e (Ejection.scale M e)
  outside : Tendsto (rho M f) atTop atTop
  inner : ∀ᶠ t in atTop, lengthAt f t ≤ Ejection.scale M e

lemma far_at (M : Masses) (hr : lengthAt f t ≤ b)
    (hi : innerMass M*b^2 + outerMass M*a^2 < inertiaAt M f t) :
    a < rho M f t := by
  rw [split_size] at hi
  by_contra! h
  exact hi.not_ge (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 2) (inner_pos M).le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) (outer_pos M).le))

lemma band (H : Flight M e D f) (hc : Short M e b) (ht : t ∈ D)
    (hi : innerMass M*(2*b)^2 + outerMass M*(4*b)^2 < inertiaAt M f t)
    (hr : lengthAt f t ≤ 2*b) : lengthAt f t ≤ b := by
  apply hc.small (H.laws _ ht)
  have ha : -(lengthAt f t) ≤ separation (f t)-rho M f t :=
    (abs_le.mp (Ejection.near_pair M (f t))).1
  linarith only [ha,hr,far_at M hr hi,hc.pos]

theorem persists (H : Flight M e D f) (hd : Ici 0 ⊆ D)
    (he : e < 0) (hi : Tendsto (inertiaAt M f) atTop atTop)
    (hh : ∃ᶠ t in atTop, lengthAt f t ≤ Ejection.scale M e) : Remote M e D f := by
  let b := Ejection.scale M e
  have hc : Short M e b := Ejection.short_of_negative M he
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hi.eventually
    (eventually_gt_atTop (innerMass M*(2*b)^2 + outerMass M*(4*b)^2)))
  obtain ⟨s,hs,h₀,h₁⟩ := (hh.and_eventually
    ((eventually_ge_atTop (0:ℝ)).and (eventually_ge_atTop a))).exists
  have hb : ∀ᶠ t in atTop, lengthAt f t ≤ b := by
    filter_upwards [eventually_ge_atTop s] with t ht
    apply band H hc (hd (h₀.trans ht)) (ha t (h₁.trans ht))
    by_contra! hk
    have hc' : ContinuousOn (lengthAt f) (Icc s t) := by
      intro u hu
      exact (pair_cont.continuousAt.comp (H.laws u (hd (h₀.trans hu.1))).cont).norm.continuousWithinAt
    have hx : lengthAt f s ≤ 2*b := by change lengthAt f s ≤ b at hs;linarith only [hs,hc.pos]
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hc' (show 2*b ∈ Icc _ _ from ⟨hx,hk.le⟩)
    have hl := band H hc (hd (h₀.trans hu.1)) (ha u (h₁.trans hu.1)) hu'.le
    linarith only [hl,hu',hc.pos]
  refine ⟨H,hd,hc,tendsto_atTop.2 (fun k => ?_),hb⟩
  filter_upwards [hb,hi.eventually (eventually_gt_atTop
    (innerMass M*b^2 + outerMass M*k^2))] with t ht hk
  exact (far_at M ht hk).le

theorem select_pair (H : Flight M e D f) (hd : Ici 0 ⊆ D)
    (he : e < 0) (hi : Tendsto (inertiaAt M f) atTop atTop) :
    Remote M e D f ∨ Remote (masses M) e D (Ejection.Cycle.next f) ∨
      Remote (masses (masses M)) e D (Ejection.Cycle.next (Ejection.Cycle.next f)) := by
  have h := Ejection.short_of_negative M he
  have hs := ((eventually_ge_atTop (0:ℝ)).mono
    (fun t ht => h.channel (H.laws t (hd ht)))).frequently
  rcases frequently_or_distrib.mp hs with hh|hh
  · exact Or.inl (persists H hd he hi hh)
  rcases frequently_or_distrib.mp hh with hn|hn
  · apply Or.inr;apply Or.inl;apply persists (Ejection.Cycle.flight H) hd he
    · rwa [Inertia.cycle_trace]
    rwa [Ejection.Cycle.level]
  apply Or.inr;apply Or.inr;apply persists (Ejection.Cycle.flight (Ejection.Cycle.flight H)) hd he
  · rwa [Inertia.cycle_trace,Inertia.cycle_trace]
  rwa [Ejection.Cycle.level,Ejection.Cycle.level]

end Drifting

end Tidal.LongRange

end ThreeBody.Space
