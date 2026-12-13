module

public import ThreeBody.SpatialPrepare

/-! # Physical times and positions from one vector-valued power series -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

/-- These coefficients use only the initial data and one fixed choice of
coordinates for each pair. The recurrence uses finitely many real operations. -/
def expansion (M : Masses) (X V : Triple3) (i : Choices) :=
  terms M (M.energyOf X V) (prepare M X V i)

def evaluate (a : ℕ → Sphere) (u : ℝ) : Sphere := ∑' n : ℕ, u^n • a n

def events (a : ℕ → Sphere) : Set ℝ :=
  (fun u => stamp (evaluate a u)) '' Ioo (-1) 1

def restoreAt (M : Masses) (X V : Triple3) (T : ℝ) (q : Triple3) :=
  shiftBy (M.center X + T • M.center V) q

def readPosition (M : Masses) (X V : Triple3) (a : ℕ → Sphere) (u : ℝ) :=
  restoreAt M X V (stamp (evaluate a u)) (projected M (evaluate a u))

def readVelocity (M : Masses) (V : Triple3) (a : ℕ → Sphere) (u : ℝ) :=
  shiftBy (M.center V) (vel M (unpack (evaluate a u)))

def approximation (M : Masses) (X V : Triple3) (T : ℝ) (a : ℕ → Sphere)
    (l r : ℚ) (N : ℕ) := restoreAt M X V T (finiteEstimate M a l r N)

lemma DiskData.agreement {a : ℕ → Sphere} {v : ℝ → Sphere} (H : DiskData v a)
    (hu : |u| < 1) : evaluate a u = v u := (H.series u hu).tsum_eq

theorem DiskData.canonical {a : ℕ → Sphere} {v : ℝ → Sphere} (H : DiskData v a) :
    DiskData (evaluate a) a := by
  refine ⟨H.coeff,fun u hu => ?_,fun u hu => ?_,fun u hu => ?_,?_⟩
  · rw [H.agreement hu]
    exact H.series u hu
  · rw [H.agreement hu]
    exact H.positive u hu
  · rw [H.agreement hu]
    exact H.bounded u hu
  intro x hx y hy h
  dsimp only
  rw [H.agreement (abs_lt.mpr hx),H.agreement (abs_lt.mpr hy)]
  exact H.clock hx hy h

theorem Covers.disk (H : Covers i X) (M : Masses) (V : Triple3) :
    DiskData (evaluate (expansion M X V i)) (expansion M X V i) := by
  obtain ⟨z,hz,h⟩ := (H.ready M V).run
  have hh := hz.motion.series.canonical
  rw [h] at hh
  exact hh

lemma restore_sub (M : Masses) (X V : Triple3) (T : ℝ) (q w : Triple3) :
    restoreAt M X V T q - restoreAt M X V T w = q - w :=
  add_sub_add_right_eq_sub _ _ _

namespace Run
variable (H : Run M e z)
include H

theorem events_eq : events (terms M e (z 0)) = lifetime M e z := by
  rw [events,←H.disk_range]
  exact Set.image_congr fun u hu => congrArg stamp (H.series.agreement (abs_lt.mpr hu))

theorem positions_at (hu : |u| < 1) :
    projected M (evaluate (terms M e (z 0)) u) =
    orbit M e z (stamp (evaluate (terms M e (z 0)) u)) := by
  rw [H.series.agreement hu,H.disk_positions]

theorem velocities_at (hu : |u| < 1) :
    vel M (unpack (evaluate (terms M e (z 0)) u)) =
    speed M e z (stamp (evaluate (terms M e (z 0)) u)) := by
  rw [H.series.agreement hu,H.disk_velocities]

end Run

end ThreeBody.Space
