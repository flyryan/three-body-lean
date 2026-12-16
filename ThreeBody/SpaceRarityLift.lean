module

public import ThreeBody.SpaceRarityRational

/-! # Reduce the two physical equations in arbitrary coordinates -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place

/-- The two exceptional branches share the same norm equation. -/
inductive Branch
  | tilt
  | still
  deriving DecidableEq

variable {S K : Type} [CommRing S] [CommRing K]

def aux : Branch → S → S → S → S → S → S
  | .tilt => moving
  | .still => quiet

def Meets (b : Branch) (k x t y z : S) : Prop :=
  norm k x t y z=0 ∧ aux b k x t y z=0

lemma map_aux (φ : S →+* K) (b : Branch) (k x t y z : S) :
    φ (aux b k x t y z) = aux b (φ k) (φ x) (φ t) (φ y) (φ z) := by
  cases b
  · exact map_moving ..
  exact map_quiet ..

variable {b : Branch}

lemma Meets.map (φ : S →+* K) {k x t y z : S} (h : Meets b k x t y z) :
    Meets b (φ k) (φ x) (φ t) (φ y) (φ z) := by
  unfold Meets
  rw [←map_norm,←map_aux,h.1,h.2,map_zero]
  exact ⟨rfl,rfl⟩

lemma Meets.back (φ : S →+* K) (hφ : Function.Injective φ) {k x t y z : S}
    (h : Meets b (φ k) (φ x) (φ t) (φ y) (φ z)) : Meets b k x t y z := by
  unfold Meets at h
  rwa [←map_norm,←map_aux,map_eq_zero_iff _ hφ,map_eq_zero_iff _ hφ] at h

/-- The two equations hold in every homogeneous coordinate system
at a physical candidate of the relevant branch. -/
structure Source (b : Branch) (k t r : ℝ) : Prop where
  positive : 0<t
  all : ∀ x z : ℝ, Meets b k x (x*t) (x*z*r) z

open Locator
variable {k t r : ℝ}

lemma Source.of_motion (hk : 1<k) (hr : 0<r) (h : Room k r t)
    (hm : minor k r t=0) : Source .tilt k t r := by
  have hk₀ := zero_lt_one.trans hk
  refine ⟨h.time,fun x z => ?_⟩
  have hd := (Locator.det_pos h.time h.early hk₀).ne'
  have he := (root_iff hr).mp (h.root hk₀ hr)
  simp only [Meets,aux,norm_eq,moving_eq x r z hd,he,hm,mul_zero,and_self]

lemma Source.of_quiet (hk : 1<k) (hr : 0<r) (h : Room k r t)
    (hm : Locator.residual k r t=0) : Source .still k t r := by
  have hk₀ := zero_lt_one.trans hk
  refine ⟨h.time,fun x z => ?_⟩
  have hd := (Locator.det_pos h.time h.early hk₀).ne'
  have he := (root_iff hr).mp (h.root hk₀ hr)
  simp only [Meets,aux,norm_eq,quiet_eq x r z hd,he,hm,mul_zero,and_self]

end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
