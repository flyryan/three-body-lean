module

public import ThreeBody.SpatialBurrauTail

/-! # Finite total variation bound and exclusion of pair collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- An ordinary part of the trajectory inside the closed bounds. -/
structure Stretch (f : ℝ → Triple3) (T t : ℝ) : Prop where
  time : T ≤ t
  initial : Departing (f T) (deriv f T)
  region : ∀ s ∈ Icc T t, Corridor (f s) (s-T)
  conserved : ∀ s ∈ Icc T t, masses.energyOf (f s) (deriv f s) ≤ -12
  velocity : ∀ s ∈ Icc T t, HasDerivAt f (deriv f s) s
  force : ∀ s ∈ Icc T t, HasDerivAt (deriv f) (masses.accel (f s)) s

namespace Stretch

lemma restrict (h : Stretch f T t) (hs : s ∈ Icc T t) : Stretch f T s :=
  let sub : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
  ⟨hs.1,h.initial,fun u hu => h.region u (sub hu),fun u hu => h.conserved u (sub hu),
    fun u hu => h.velocity u (sub hu),fun u hu => h.force u (sub hu)⟩

theorem change (h : Stretch f T t) :
    |turn (f t) (deriv f t) - turn (f T) (deriv f T)| ≤ 2/28 := by
  have hh (s : ℝ) (hs : s ∈ Icc T t) :
      |turn (f s) (masses.accel (f s))| ≤ 2/(28+(s-T))^2 :=
    (h.region s hs).torque (sub_nonneg.mpr hs.1)
  have hl := lower (p₀ := fun u => turn (f u) (deriv f u)) h.time
    (by norm_num : (0:ℝ) ≤ 2) (fun s hs => ⟨_,turn_deriv (h.velocity s hs) (h.force s hs),
      (abs_le.mp (hh s hs)).1⟩)
  have hr := lower (p₀ := fun u => -turn (f u) (deriv f u)) h.time
    (by norm_num : (0:ℝ) ≤ 2) (fun s hs => ⟨_,(turn_deriv (h.velocity s hs) (h.force s hs)).neg,
      neg_le_neg (abs_le.mp (hh s hs)).2⟩)
  rw [abs_le]
  constructor <;> linarith only [hl,hr]

theorem rotation (h : Stretch f T t) : 1/6 ≤ |turn (f t) (deriv f t)| := by
  have hb := abs_sub_abs_le_abs_sub (turn (f T) (deriv f T)) (turn (f t) (deriv f t))
  rw [abs_sub_comm (turn (f T) _)] at hb
  linarith only [hb,h.initial.rotation,h.change]

theorem inside (h : Stretch f T t) : 1/648 < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < 2 := by
  have ht := right_mem_Icc.mpr h.time
  have hn := h.region t ht
  exact radius hn.upper (by linarith only [hn.distance,h.time]) (h.conserved _ ht) h.rotation

end Stretch

end Burrau

end ThreeBody.Space
