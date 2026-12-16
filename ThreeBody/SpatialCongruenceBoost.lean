module

public import ThreeBody.SpatialCongruenceGram

/-! # Changing the position and velocity of the whole system -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection (Frame.send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


def move (x y : E) (f : ℝ → Triple3) (t : ℝ) := shiftBy (x + t • y) (f t)

lemma moved_deriv (x y : E) (h : HasDerivAt f V t) :
    HasDerivAt (move x y f) (shiftBy y V) t :=
  h.add (line_deriv x y t)

lemma regular (x y : E) (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (move x y f t)) :
    M.energyOf (move x y f t) (deriv (move x y f) t) = e ∧
    DifferentiableAt ℝ (move x y f) t ∧
    HasDerivAt (deriv (move x y f)) (M.accel (move x y f t)) t := by
  have hj := (shift_ordinary _ _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := moved_deriv x y hd.hasDerivAt
  refine ⟨by rw [hh.deriv,move,shift_energy,he],hh.differentiableAt,?_⟩
  rw [show M.accel (move x y f t) = M.accel (f t) from shift_accel _ _ _]
  apply (ha.add_const (diag y)).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (moved_deriv x y (hu.regular hv).2.1.hasDerivAt).deriv

lemma moved_contact (x y : E) {edge z : ℝ → E} (h : Crossing edge z t) :
    Crossing edge (fun s => z s + (x + s • y)) t :=
  ⟨h.1.add (line_deriv x y t).differentiableAt.fst,h.2⟩

/-- A Galilean shift preserves the physical laws even at a binary collision. -/
theorem flight (x y : E) (A : Flight M e D f) : Flight M e D (move x y f) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [move,shift_spread];exact hx.apart,?_,?_,regular x y A ht,?_,?_,?_⟩
  · exact hx.cont.add (line_deriv x y t).continuousAt
  · simp only [move,shift_center]
    exact hx.center.add (line_deriv x y t).differentiableAt.fst
  all_goals
    simp only [move,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_left_inj,
      add_sub_add_right_eq_sub]
    intro he
  · exact moved_contact x y (hx.first he)
  · exact moved_contact x y (hx.second he)
  exact moved_contact x y (hx.last he)

end ThreeBody.Space.Congruence
