module

public import ThreeBody.SpatialCongruenceException
public import ThreeBody.SpatialWeighRelease

/-! # The masses and the whole orbit from six readings -/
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

variable {N : Masses}

open Weighing (Strict Acceleration Bends)

/-- With zero initial velocities the three lengths alone fix the launch
up to a rigid map, once the masses are known. -/
lemma rest_shape (h : distances P = distances Q) : Equivalent P 0 Q 0 := by
  apply criterion.mpr
  change (‖a P‖,‖b P‖,‖c P‖) = (‖a Q‖,‖b Q‖,‖c Q‖) at h
  simp only [Prod.mk.injEq] at h
  have ha : a 0 = 0 := sub_self _
  have hb : b 0 = 0 := sub_self _
  have hc : c 0 = 0 := sub_self _
  simp [rows,data,skew,ha,hb,hc,h.1,h.2.1,h.2.2]

/-- Gravity and six readings suffice to identify every relative position
for the whole maximal lifetime. Even the masses can differ at the outset. -/
theorem six_identify (H : MaximalFlight M P 0 D f) (K : MaximalFlight N Q 0 F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (ha : Acceleration f = Acceleration g) (hg : M.G=N.G) :
    M=N ∧ Together P 0 Q 0 D F f g := by
  obtain rfl := Weighing.six H K hs hn hr ha hg
  exact ⟨rfl,(together_iff H K hs.ordinary (hs.transfer hr).ordinary).mpr (rest_shape hr)⟩

/-- Unknown masses and arbitrary initial velocities. If the initial triangle
is strict and non-equilateral, add the three relative speeds to the three
ordinary length graphs through order three. -/
theorem moving_identify (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (hv : distances V = distances W) (hb : Bends f = Bends g)
    (hg : M.G=N.G) (hh : Observations 3 f g) :
    M=N ∧ Together P V Q W D F f g := by
  obtain rfl := Weighing.weigh H K hs hn hr hv hb hg
  have ho := hs.ordinary
  have hp := (hs.transfer hr).ordinary
  have he := (three H K ho hp hn).mp hh
  refine ⟨rfl,?_⟩
  rcases (classify H K ho hp).mp he with h|h
  · exact h
  exact False.elim (hn (H.position ▸ h.2 0 H.flight.origin))

end ThreeBody.Space.Congruence
