module

public import ThreeBody.SevenOutput

/-! # From bounds on derivatives to a stable inverse for a selection of readings -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Recovery

abbrev State := Fin 12 → ℝ
abbrev Slot := Fin 14
abbrev Report := Slot → ℝ
abbrev Selection := Finset Slot
def domain (r : ℝ) := Metric.closedBall (0 : State) r

/-- The readings are ordered by pass number, with a time and a distance
for each pass. Missing entries are omitted by restricting the domain. -/
def restrict (J : Selection) (Y : Report) : J → ℝ := fun i => Y i

def defect (F : State → Report) (J : Selection) (B : (J → ℝ) →L[ℝ] State)
    (x : State) := x - B (restrict J (F x))

/-- A certificate for one choice of readings. A numerical verification
would have to supply a matrix B and bound its derivative defect over the
entire box. The inverse Lipschitz inequality is not assumed. -/
structure Certificate (F : State → Report) (J : Selection) (r L : ℝ) where
  B : (J → ℝ) →L[ℝ] State
  q : ℝ
  below : q < 1
  bound : ‖B‖ ≤ (1-q)*L
  diff : ∀ x ∈ domain r, DifferentiableAt ℝ (defect F J B) x
  small : ∀ x ∈ domain r, ‖fderiv ℝ (defect F J B) x‖ ≤ q

variable {F : State → Report} {J : Selection} {r L ε : ℝ} {x z : State} {Y : Report}

namespace Certificate
variable (C : Certificate F J r L)

theorem contracts (hx : x ∈ domain r) (hz : z ∈ domain r) :
    ‖defect F J C.B x - defect F J C.B z‖ ≤ C.q * ‖x-z‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le C.diff C.small
    (convex_closedBall (0 : State) r) hz hx

include C in
theorem inverse (hx : x ∈ domain r) (hz : z ∈ domain r) :
    ‖x-z‖ ≤ L * ‖restrict J (F x) - restrict J (F z)‖ := by
  let a := restrict J (F x) - restrict J (F z)
  have he : x-z = (defect F J C.B x - defect F J C.B z) + C.B a := by
    unfold defect a
    rw [map_sub]
    abel
  have hh : ‖x-z‖ ≤ C.q * ‖x-z‖ + (1-C.q)*L*‖a‖ := by
    calc
      _ = ‖(defect F J C.B x - defect F J C.B z) + C.B a‖ := congrArg norm he
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (C.contracts hx hz)
        ((C.B.le_opNorm a).trans (mul_le_mul_of_nonneg_right C.bound (norm_nonneg a))))
  change ‖x-z‖ ≤ L * ‖a‖
  apply le_of_mul_le_mul_left _ (sub_pos.mpr C.below)
  linarith only [hh]

include C in
theorem unique (hx : x ∈ domain r) (hz : z ∈ domain r)
    (h : ∀ i ∈ J, F x i = F z i) : x = z := by
  have he : restrict J (F x) = restrict J (F z) := funext fun i => h i i.2
  have hh := C.inverse hx hz
  simpa [he,sub_eq_zero] using hh

/-- One update, with possible errors in every retained reading. -/
theorem correction (hx : x ∈ domain r) (hz : z ∈ domain r)
    (he : ‖restrict J Y - restrict J (F x)‖ ≤ ε) :
    ‖z + C.B (restrict J Y - restrict J (F z)) - x‖ ≤
      C.q * ‖z-x‖ + ‖C.B‖ * ε := by
  have hh : z + C.B (restrict J Y - restrict J (F z)) - x =
      (defect F J C.B z - defect F J C.B x) + C.B (restrict J Y - restrict J (F x)) := by
    unfold defect
    rw [map_sub,map_sub]
    abel
  rw [hh]
  exact (norm_add_le _ _).trans (add_le_add (C.contracts hz hx)
    ((C.B.le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg C.B))))

end Certificate
end Recovery

end ThreeBody
