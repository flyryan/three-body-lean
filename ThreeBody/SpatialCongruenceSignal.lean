module

public import ThreeBody.SpatialCongruenceScaleFlight

/-! # Identical size and lifetime at any prescribed gravity -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

variable {s : ℝ} {N L : Masses}

open Tidal.LongRange (inertiaAt)
namespace Scale

theorem readings (h : Scale s M N) (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    ∃ g, MaximalFlight N (s • P) (s • V) D g ∧
      (∀ t ∈ D, g t = s • f t) ∧ EqOn (inertiaAt M f) (inertiaAt N g) D := by
  obtain ⟨g,K,he⟩ := h.maximal H ho
  refine ⟨g,K,he,?_⟩
  intro t ht
  rw [inertiaAt,inertiaAt,he _ ht,h.spread]

theorem ambiguity (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P)
    (ht : 0 < t) :
    ∃ s N g, Scale s M N ∧ N.G=t ∧ MaximalFlight N (s • P) (s • V) D g ∧
      (∀ u ∈ D, g u = s • f u) ∧ EqOn (inertiaAt M f) (inertiaAt N g) D := by
  obtain ⟨s,N,h,hg⟩ := prescribe M ht
  obtain ⟨g,K,he,hh⟩ := h.readings H ho
  exact ⟨s,N,g,h,hg,K,he,hh⟩

theorem unequal_total (h : Scale s M N) (hg : M.G ≠ N.G) : M.total ≠ N.total := by
  intro hh
  have ht : M.total * s^2 = M.total := (eq_div_iff (by have := h.pos;positivity)).mp
    (hh.trans h.total)
  have hs := mul_left_cancel₀ M.total_pos.ne' (ht.trans (mul_one _).symm)
  have he := (sq_eq_sq₀ h.pos.le zero_le_one).mp (hs.trans (one_pow 2).symm)
  apply hg
  rw [h.grav,he,one_pow,one_mul]

/-- The sign and power in the scale relation are forced by Newtonian time. -/
theorem compatible (h : Scale s M N) : N.G^2 * (1/s^2)^5 = M.G^2 := by
  have := h.pos
  rw [h.grav]
  field_simp

end Scale

end ThreeBody.Space.Congruence
