module

public import ThreeBody.SpatialTuneCatalog

/-! # When a binary collision occurs, which pass it occurs on and a deadline -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

variable {τ : ℕ → ℝ}

theorem catalog_of_launch (hk : |k| ≤ 1/100)
    (g : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f) :
    ∃ τ, H.Catalog k D f τ := by
  have F : Trial (φ k) k D f := ⟨g,H.fast k,hk⟩
  obtain ⟨α,hα⟩ := F.exists_ray
  exact ⟨_,H.catalog ⟨_,_,α,F,hα⟩⟩

theorem catalog_exists (hk : |k| ≤ 1/100) : ∃ D f τ, H.Catalog k D f τ := by
  obtain ⟨F⟩ := H.pull hk
  exact ⟨_,_,_,H.catalog F⟩

theorem event (C : H.Catalog k D f τ) (n : ℕ) :
    ¬ Sundman.ordinary (f (τ n)) ↔ k = H.contact n := by
  rw [C.contact _ ((by positivity : 0 ≤ ((n:ℝ)+1)/4).trans (C.dates n).1)]
  constructor
  · rintro ⟨m,he,hm⟩
    rwa [C.ordered.injective he]
  exact fun h => ⟨n,rfl,h⟩

theorem one_collision (C : H.Catalog k D f τ) :
    (∃! t, 0 ≤ t ∧ ¬ Sundman.ordinary (f t)) ↔ k ∈ range H.contact := by
  constructor
  · rintro ⟨t,⟨ht,h⟩,_⟩
    obtain ⟨n,_,hn⟩ := (C.contact t ht).mp h
    exact ⟨_,hn.symm⟩
  rintro ⟨n,rfl⟩
  refine ⟨τ n,⟨(by positivity : 0 ≤ ((n:ℝ)+1)/4).trans (C.dates n).1,
    (H.event C n).mpr rfl⟩,?_⟩
  rintro t ⟨ht,h⟩
  obtain ⟨m,rfl,hm⟩ := (C.contact t ht).mp h
  rw [H.ordered.injective hm]

theorem never (C : H.Catalog k D f τ) :
    (∀ t ≥ 0, Sundman.ordinary (f t)) ↔ k ∉ range H.contact := by
  constructor
  · intro h hk
    obtain ⟨t,⟨ht,he⟩,_⟩ := (H.one_collision C).mpr hk
    exact he (h t ht)
  intro h t ht
  by_contra hn
  obtain ⟨n,_,he⟩ := (C.contact t ht).mp hn
  exact h ⟨_,he.symm⟩

/-- A collision must occur by this deadline, or it never occurs. -/
theorem deadline (C : H.Catalog k D f τ) (ht : 0 ≤ t) (hs : ¬ Sundman.ordinary (f t)) :
    H.tuned < k ∧ k < 0 ∧ (k-H.tuned)*t^2 ≤ 4320 := by
  obtain ⟨n,rfl,hn⟩ := (C.contact _ ht).mp hs
  rw [hn]
  refine ⟨H.above n,H.negative n,?_⟩
  have hh := (le_div_iff₀ (by positivity)).mp (H.residual_radius n)
  have he := pow_le_pow_left₀ ht (C.dates n).2 2
  linarith only [hh,mul_le_mul_of_nonneg_left he (sub_pos.mpr (H.above n)).le]

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
