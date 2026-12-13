module

public import ThreeBody.SpatialRead

/-! # A single Taylor series for arbitrary initial positions and velocities in space -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

/-- A physical solution represented by one series. The series describes
time and position at contact, with velocities read only at ordinary times. -/
structure Formula (M : Masses) (X V : Triple3) (a : ℕ → Sphere) (f : ℝ → Triple3) : Prop where
  maximal : MaximalFlight M X V (events a) f
  disk : DiskData (evaluate a) a
  position : ∀ u : ℝ, |u| < 1 → readPosition M X V a u = f (stamp (evaluate a u))
  velocity : ∀ u : ℝ, |u| < 1 → Sundman.ordinary (f (stamp (evaluate a u))) →
    HasDerivAt f (readVelocity M V a u) (stamp (evaluate a u))

theorem Start.formula (H : Start M X V z) (h : Sundman.ordinary X) :
    Formula M X V (terms M (M.energyOf X V) (z 0)) (solution M X V z) := by
  refine ⟨by rw [H.motion.events_eq]; exact H.maximal h,H.motion.series.canonical,?_,?_⟩
  · intro u hu
    rw [readPosition,H.motion.positions_at hu]
    rfl
  intro u hu hc
  have ht : stamp (evaluate (terms M (M.energyOf X V) (z 0)) u) ∈
      lifetime M (M.energyOf X V) z := by
    rw [←H.motion.events_eq]
    exact ⟨u,abs_lt.mp hu,rfl⟩
  rw [readVelocity,H.motion.velocities_at hu]
  exact (H.motion.newton ht hc).1

theorem Covers.formula (H : Covers i X) (M : Masses) (V : Triple3) :
    ∃ f, Formula M X V (expansion M X V i) f := by
  obtain ⟨z,hz,h⟩ := (H.ready M V).run
  have hh := hz.formula H.ordinary
  rw [h] at hh
  exact ⟨_,hh⟩

/-- The right side of the coefficient recurrence involves no unknown
sample of the trajectory. Every choice of three distinct points is allowed. -/
theorem spatial_series (M : Masses) (X V : Triple3) (h : Sundman.ordinary X) :
    ∃ f, Formula M X V (expansion M X V (preferred X)) f :=
  (preferred_covers h).formula M V

namespace Formula
variable {a b : ℕ → Sphere} (H : Formula M X V a f)
include H

theorem same_flight (I : Formula M X V b g) :
    events a = events b ∧ EqOn f g (events a) := H.maximal.unique I.maximal

theorem at_time (h : T ∈ events a) :
    ∃! u : ℝ, |u| < 1 ∧ stamp (evaluate a u) = T := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,⟨abs_lt.mpr hu,rfl⟩,fun _ h => H.disk.clock.injOn (abs_lt.mp h.1) hu h.2⟩

theorem tail (hu : |u| < 1) (N : ℕ) :
    ‖evaluate a u - partialState a u N‖ ≤ 3 * |u|^N / (1-|u|) :=
  H.disk.tail le_rfl hu N

theorem all_times (h : M.angular X V x y ≠ 0) : events a = univ := H.maximal.all x y h

end Formula

end ThreeBody.Space
