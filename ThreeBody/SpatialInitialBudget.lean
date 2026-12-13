module

public import ThreeBody.SpatialAllowance

/-! # Choosing the length and accuracy of the computation from the physical initial data -/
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

def protectionAt (M : Masses) (X V : Triple3) (x y : E) (i : Choices) (T : ℝ) :=
  envelope M (M.energyOf X V) |T| (reserve (M.angular X V x y) x y) (prepare M X V i)

def flightBudget (M : Masses) (X V : Triple3) (x y : E) (i : Choices) (T ε : ℝ) :=
  let e := M.energyOf X V
  let b := protectionAt M X V x y i T
  budget M e T ε b (reach M e |T| b)

lemma starting_spin (H : Start M X V z) (x y : E) :
    angular (z 0) x y = M.angular X V x y := by
  rw [←(H.motion.valid 0).angular_eq H.regular,H.positions,H.velocities,centered_angular]

def Suitable (P : Plan) (M : Masses) (X V : Triple3) (x y : E) (i : Choices) (T ε : ℝ) :=
  let b := protectionAt M X V x y i T
  let e := M.energyOf X V
  Fits P M e T ε b (reach M e |T| b)

theorem controlled_start (H : Start M X V z) (h₀ : z 0 = prepare M X V i)
    (h : M.angular X V x y ≠ 0) (T : ℝ) :
    let b := protectionAt M X V x y i T
    Controlled M (M.energyOf X V) z T b (reach M (M.energyOf X V) |T| b) := by
  have hh := ahead H.motion ((starting_spin H x y).trans_ne h) T
  dsimp only [spinFloor] at hh
  rw [starting_spin H,h₀] at hh
  exact hh

theorem suitable (hi : Covers i X) (h : M.angular X V x y ≠ 0) (T : ℝ) (hε : 0 < ε) :
    Suitable (flightBudget M X V x y i T ε) M X V x y i T ε := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  exact budget_fits M _ T _ (controlled_start H h₀ h T).positive hε

theorem prescribed (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i T ε) :
    Planned P M (M.energyOf X V) (starting M X V i) T ε := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  have h' := plan H.motion (controlled_start H h₀ h T) hp
  rw [h₀] at h'
  exact h'

/-- The same trial works for every implementation meeting the rounding
conditions. It succeeds without prior estimates on the number of encounters. -/
theorem before_flight (hi : Covers i X) (h : M.angular X V x y ≠ 0) (T : ℝ) (hε : 0 < ε) :
    Planned (flightBudget M X V x y i T ε) M (M.energyOf X V) (starting M X V i) T ε :=
  prescribed hi h (suitable hi h T hε)

end Horizon

end ThreeBody.Space
