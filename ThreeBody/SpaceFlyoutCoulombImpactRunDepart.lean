module

public import ThreeBody.SpaceFlyoutCoulombImpactRunHit

/-! # The two directions hit opposite pairs at disjoint inertia levels -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
namespace Shuttle
open Ejection.Line (pt Inline)
open Horizon.PositiveTime (signedRate guard guard_safe)
variable {κ₀ σ₀ : ℝ} {u₁ u₂ v₁ v₂ : ℝ → ℝ}
lemma outward_reading (H : MaximalFlight body start (kick 1) D f) (ht : 0 < t) :
    1320/41 < inertiaAt body f t ∧ 0 < deriv (inertiaAt body f) t := by
  have g := forward (show Sign 1 from Or.inl rfl) H
  have he := dilation_eq H.flight H.flight.origin (show Sundman.ordinary (f 0) by
    rw [H.position]; exact ordinary)
  rw [H.position,H.velocity.deriv,radial,mul_one] at he
  have hm := g.momentum le_rfl ht.le
  have hi := g.rise le_rfl ht.le
  have h₀ : inertiaAt body f 0=1320/41 := by rw [inertiaAt,H.position,size]
  rw [he,h₀] at hi
  rw [he,dilationAt] at hm
  exact ⟨by linarith only [hi,ht],by linarith only [hm]⟩

lemma small_reading (hi : Inline P) (ha : ab P=0) (hb : 0 ≤ bc P) (hh : bc P ≤ 3) :
    body.spread P ≤ 360/41 := by
  obtain ⟨h₁,h₂,h₃⟩ := distances hi
  have hs : bc P^2 ≤ (3:ℝ)^2 := by gcongr
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,body,Masses.total,
    h₁,h₂,h₃,ha,zero_add,Ejection.Line.pt_norm,sq_abs]
  linarith only [hs]

theorem forward_hit (H : MaximalFlight body start (kick 1) D f) :
    ∃ t ∈ Ioc (0:ℝ) (1/100), t ∈ D ∧ Excluded body f t 32 ∧
    1320/41 < inertiaAt body f t ∧ 0 < deriv (inertiaAt body f) t := by
  have j : Shot 1 D f := ⟨Or.inl rfl,H⟩
  obtain ⟨t,ht,h,h₀⟩ := j.stop
  obtain ⟨_,hb,hs,hk⟩ := j.boundary ht.1 h₀
  rw [lin] at hk
  have ha : 0 < ab (f t) := by linarith only [ht.1,hb,hk]
  have he : bc (f t)=0 := by
    rw [test,min_le_iff] at h
    exact le_antisymm (h.resolve_left ha.not_ge) hb
  have hv := (distances (j.inline ht.1.le)).2.1
  rw [he,Ejection.Line.pt_zero] at hv
  exact ⟨t,⟨ht.1,by linarith only [hs,hk,he]⟩,j.in_domain ht.1.le,
    Or.inl ⟨(sub_eq_zero.mp hv).symm,rfl⟩,outward_reading H ht.1⟩

theorem backward_hit (H : MaximalFlight body start (kick (-1)) D f) :
    ∃ t ∈ Ioc (0:ℝ) (1/50), t ∈ D ∧ (f t).1=(f t).2.1 ∧ inertiaAt body f t ≤ 360/41 := by
  have j : Shot (-1) D f := ⟨Or.inr rfl,H⟩
  obtain ⟨t,ht,h,h₀⟩ := j.stop
  obtain ⟨ha,_,hs,hk⟩ := j.boundary ht.1 h₀
  rw [lin] at hk
  have hb : 0 < bc (f t) := by linarith only [ht.1,ha,hk]
  have he : ab (f t)=0 := by
    rw [test,min_le_iff] at h
    exact le_antisymm (h.resolve_right hb.not_ge) ha
  have hi := j.inline ht.1.le
  have hv := (distances hi).1
  rw [he,Ejection.Line.pt_zero] at hv
  exact ⟨t,ht,j.in_domain ht.1.le,(sub_eq_zero.mp hv).symm,
    small_reading hi he hb.le (by linarith only [he,hs])⟩

end Shuttle

end Impact

end Tidal.LongRange

end ThreeBody.Space
