module

public import ThreeBody.SpaceFlyoutRate

/-! # Conditional escape estimates on a regular time interval. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

/-- These inequalities use only data at one instant. -/
structure Ready (M : Masses) (L v j e : ℝ) (P Z : Triple3) : Prop where
  test : Test M L v j e
  small : ‖pair P‖ < L
  dist : 4*L < ‖offset M P‖
  forward : 0 < speed M P Z
  surplus : v^2 ≤ credit M P Z
  rotation : j + M.G*M.m₁/(12*v) ≤ |Burrau.turn P Z|

structure Region (M : Masses) (L j : ℝ) (P : Triple3) : Prop extends Room M L P where
  lower : floorRadius M j ≤ ‖pair P‖

lemma Ready.region (h : Ready M L v j e P Z) (he : M.energyOf P Z ≤ e) :
    Region M L j P := by
  have hr : Room M L P := ⟨h.dist.le,h.small.le,h.test.length⟩
  have hh : 0 < M.G*M.m₁/(12*v) :=
    div_pos (mul_pos M.grav M.h₁) (mul_pos (by norm_num) h.test.pace)
  exact ⟨hr,(h.test.separate hr he h.surplus (by linarith only [hh,h.rotation])).le⟩

lemma Region.apart (h : Region M L j P) :
    Newton.Apart P (min (3*L) (floorRadius M j)) :=
  ⟨(min_le_left ..).trans h.toRoom.clear.1,(min_le_right ..).trans h.lower,
   (min_le_left ..).trans h.toRoom.clear.2⟩

lemma Test.margin (h : Test M L v j e) : 0 < min (3*L) (floorRadius M j) :=
  lt_min (mul_pos (by norm_num) h.length) (floor_pos M h.spin)

/-- A regular interval on which the coarse region has not been left. -/
structure Reach (M : Masses) (L v j e : ℝ) (f : ℝ → Triple3) (T t : ℝ) : Prop where
  time : T ≤ t
  initial : Ready M L v j e (f T) (deriv f T)
  region : ∀ s ∈ Icc T t, Region M L j (f s)
  conserved : ∀ s ∈ Icc T t, M.energyOf (f s) (deriv f s) ≤ e
  velocity : ∀ s ∈ Icc T t, HasDerivAt f (deriv f s) s
  accel : ∀ s ∈ Icc T t, HasDerivAt (deriv f) (M.accel (f s)) s

namespace Reach

lemma restrict (h : Reach M L v j e f T t) (hs : s ∈ Icc T t) : Reach M L v j e f T s :=
  let sub : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
  ⟨hs.1,h.initial,fun u hu => h.region u (sub hu),fun u hu => h.conserved u (sub hu),
    fun u hu => h.velocity u (sub hu),fun u hu => h.accel u (sub hu)⟩

lemma conditional (h : Reach M L v j e f T t) (hg : ∀ s ∈ Icc T t, 0 ≤ speed M (f s) (deriv f s)) :
    v^2 ≤ credit M (f t) (deriv f t) := by
  refine h.initial.surplus.trans (increase (p₀ := fun s => credit M (f s) (deriv f s))
    h.time fun s hs => ?_)
  exact ⟨_,credit_deriv (h.region s hs).toRoom (h.velocity s hs) (h.accel s hs),
    rate_nonneg (h.region s hs).toRoom (hg s hs)⟩

theorem forward (h : Reach M L v j e f T t) : ∀ s ∈ Icc T t, 0 ≤ speed M (f s) (deriv f s) := by
  let A := {s | 0 ≤ speed M (f s) (deriv f s)}
  have hg (s : ℝ) (hs : s ∈ Icc T t) : ContinuousAt (fun u => speed M (f u) (deriv f u)) s :=
    (speed_deriv (h.region s hs).toRoom (h.velocity s hs) (h.accel s hs)).continuousAt
  have hc : IsClosed (A ∩ Icc T t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const
      (f := fun _ => 0) (g := fun u => speed M (f u) (deriv f u))
      (fun s hs => (hg s hs).continuousWithinAt)
  change Icc T t ⊆ A
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h.initial.forward.le ?_
  intro s hs hh
  have hu := Ico_subset_Icc_self hs
  have hp := fast (h.region s hu).toRoom (hh (right_mem_Icc.mpr hs.1))
    ((h.restrict hu).conditional (fun _ hx => hh hx))
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [(hg s hu).eventually_const_lt (lt_trans h.initial.test.pace hp)]
    with u hpos
  exact hpos.le

theorem surplus (h : Reach M L v j e f T t) : v^2 ≤ credit M (f t) (deriv f t) :=
  h.conditional h.forward

theorem rapid (h : Reach M L v j e f T t) : v < speed M (f t) (deriv f t) :=
  fast (h.region t (right_mem_Icc.mpr h.time)).toRoom
    (h.forward t (right_mem_Icc.mpr h.time)) h.surplus

theorem small (h : Reach M L v j e f T t) : ‖pair (f t)‖ < L :=
  (h.initial.test.lock (h.region t (right_mem_Icc.mpr h.time)).toRoom
    (h.conserved t (right_mem_Icc.mpr h.time)) h.surplus).2.1

theorem progress (h : Reach M L v j e f T t) : 4*L + v*(t-T) < ‖offset M (f t)‖ := by
  have hi := increase (p₀ := fun s => ‖offset M (f s)‖ - v*s)
    h.time fun s hs => ⟨_,(radius_deriv (h.region s hs).toRoom (h.velocity s hs)).sub
      ((hasDerivAt_id' s).const_mul v),by linarith only [(h.restrict hs).rapid]⟩
  linarith only [hi,h.initial.dist]

end Reach
end Flyout

end ThreeBody.Space
