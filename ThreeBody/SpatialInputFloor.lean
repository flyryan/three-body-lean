module

public import ThreeBody.SpatialInertiaMinimum
public import ThreeBody.SpatialFiniteAnswer

/-! # Position budgets from a size estimate in physical coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

lemma inertia_start (H : Start M X V z) : inertia M (z 0) = M.spread X := by
  rw [inertia,H.positions,centered_spread]

lemma radial_start (H : Start M X V z) : radial (z 0) = M.relative X V := by
  rw [←(H.motion.valid 0).radial_eq H.regular,H.positions,H.velocities]
  simp only [Masses.relative,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]

/-- The size estimate is uniform over the choice of lifted starting data. -/
def Safe (M : Masses) (X V : Triple3) (T a : ℝ) :=
  0 < a ∧ ∀ z, Start M X V z → Floor M (M.energyOf X V) z T a

def predicted (M : Masses) (X V : Triple3) (T : ℝ) :=
  initialFloor (M.spread X) (M.relative X V) (M.energyOf X V) T

theorem predicted_safe (ha : 0 < predicted M X V T) :
    Safe M X V T (predicted M X V T) := by
  refine ⟨ha,fun z H => ?_⟩
  have h := finite_floor H.motion T
  rwa [inertia_start H,radial_start H] at h

theorem Safe.reached (hs : Safe M X V T a) (hx : Sundman.ordinary X) (H : MaximalFlight M X V D f) :
    T ∈ D := by
  obtain ⟨z,h⟩ := start M X V hx
  rw [(H.unique (h.maximal hx)).1]
  exact floor_time h.motion hs.1 (hs.2 _ h)

def ofFloor (M : Masses) (X V : Triple3) (i : Choices) (T ε a : ℝ) :=
  let e := M.energyOf X V
  let b := guardAt M e T a (prepare M X V i)
  budget M e T ε b (reach M e |T| b)

theorem Safe.plan (hs : Safe M X V T a) (hi : Covers i X) (hε : 0 < ε) :
    Planned (ofFloor M X V i T ε a) M (M.energyOf X V) (starting M X V i) T ε := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  have hc := floor_control H.motion hs.1 (hs.2 z H)
  rw [h₀] at hc
  have hp := Horizon.plan H.motion hc (budget_fits M _ T _ hc.positive hε)
  rwa [h₀] at hp

theorem Safe.answers (hs : Safe M X V T a) (H : MaximalFlight M X V D f)
    (hi : Covers i X) (hε : 0 < ε) :
    T ∈ D ∧ Answers (ofFloor M X V i T ε a) M X V i T ε f :=
  ⟨hs.reached hi.ordinary H,guaranteed H hi (hs.plan hi hε)⟩

theorem predicted_answers (H : MaximalFlight M X V D f) (hi : Covers i X) (hε : 0 < ε)
    (ha : 0 < predicted M X V T) :
    T ∈ D ∧ Answers (ofFloor M X V i T ε (predicted M X V T)) M X V i T ε f :=
  (predicted_safe ha).answers H hi hε

end Horizon

end ThreeBody.Space
