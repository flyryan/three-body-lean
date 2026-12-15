module

public import ThreeBody.SpatialTuneData

/-! # Controlling the rate of change of the angle -/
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

namespace Sweep
variable (H : Sweep p k)

open Newton.Ribbon.Sec (Bound)
namespace Matched
variable {δ : ℝ} {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

lemma drives (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (21/100) (3/1000) (F.drive s) (G.drive s) :=
  ((K.thermal hs).add (K.fluxes hs)).weaken (K.near hs).amplitude.le
    (by norm_num) (by norm_num)

lemma powers (hs : 0 ≤ s) :
    Bound (scale (runway b s) δ) (5/4) (9/20) (F.power s) (G.power s) := by
  have h₁ := K.span hs
  have h₂ := K.spins hs
  have h := ((K.thermal hs).mul (h₁.mul h₁)).sub (h₂.mul h₂)
  have ht := (K.near hs).amplitude.le
  refine ⟨?_,?_,?_⟩
  · rw [Real.norm_eq_abs,abs_of_pos (F.positive hs)]
    exact (F.amplitude hs).2
  · rw [Real.norm_eq_abs,abs_of_pos (G.positive hs)]
    exact (G.amplitude hs).2
  rw [F.norm_id hs,G.norm_id hs,add_sub_assoc _ _ (F.spin s^2),
    add_sub_assoc _ _ (G.spin s^2),add_sub_add_left_eq_sub,
    sq (F.radius s),sq (G.radius s),sq (F.spin s),sq (G.spin s)]
  exact h.rise.trans (mul_le_mul_of_nonneg_right (by norm_num) ht)

lemma rate (hs : 0 ≤ s) :
    |F.speed s-G.speed s| ≤ runway b s * δ / 20 := by
  have h := ((K.change hs).mul ((K.drives hs).mul (K.span hs))).div
    (K.powers hs) (by norm_num : 0 < (3/4:ℝ)) (F.amplitude hs).1 (G.amplitude hs).1
  have h' := (h.weaken (K.near hs).amplitude.le le_rfl
    (by norm_num : _ ≤ (5/4:ℝ))).rise
  rw [speed,speed,sub_sub_sub_cancel_left,abs_sub_comm]
  rw [Real.norm_eq_abs,scale] at h'
  linarith only [h']

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
