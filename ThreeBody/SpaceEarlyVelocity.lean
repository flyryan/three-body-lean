module

public import ThreeBody.SpaceEarlyReserve

/-! # Positive speed and trapped binary size on every finite prefix. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace Burrau
open Seven (masses initial)
namespace Early

variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k : ℝ}
/-- A regular interval on which the coarse region has not been left. -/
structure Reach (f : ℝ → Triple3) (T t : ℝ) : Prop where
  time : T ≤ t
  initial : Leaving (f T) (deriv f T)
  region : ∀ s ∈ Icc T t, Region (f s)
  conserved : ∀ s ∈ Icc T t, masses.energyOf (f s) (deriv f s) ≤ -64/5
  velocity : ∀ s ∈ Icc T t, HasDerivAt f (deriv f s) s
  accel : ∀ s ∈ Icc T t, HasDerivAt (deriv f) (masses.accel (f s)) s

namespace Reach

lemma restrict (h : Reach f T t) (hs : s ∈ Icc T t) : Reach f T s :=
  let sub : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
  ⟨hs.1,h.initial,fun u hu => h.region u (sub hu),fun u hu => h.conserved u (sub hu),
    fun u hu => h.velocity u (sub hu),fun u hu => h.accel u (sub hu)⟩

lemma conditional (h : Reach f T t) (hg : ∀ s ∈ Icc T t, 0 ≤ radial (f s) (deriv f s)) :
    9/2 ≤ reserve (f t) (deriv f t) := by
  refine h.initial.surplus.trans (increase (p₀ := fun s => reserve (f s) (deriv f s))
    h.time fun s hs => ?_)
  exact ⟨_,reserve_deriv (h.region s hs).toRoom (h.velocity s hs) (h.accel s hs),
    rate_nonneg (h.region s hs).toRoom (hg s hs)⟩

theorem forward (h : Reach f T t) : ∀ s ∈ Icc T t, 0 ≤ radial (f s) (deriv f s) := by
  let L := {s | 0 ≤ radial (f s) (deriv f s)}
  have hg (s : ℝ) (hs : s ∈ Icc T t) : ContinuousAt (fun u => radial (f u) (deriv f u)) s :=
    (speed_deriv (h.region s hs).toRoom (h.velocity s hs) (h.accel s hs)).continuousAt
  have hc : IsClosed (L ∩ Icc T t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_le continuousOn_const
      (f := fun _ => 0) (g := fun u => radial (f u) (deriv f u))
      (fun s hs => (hg s hs).continuousWithinAt)
  change Icc T t ⊆ L
  refine hc.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h.initial.forward.le ?_
  intro s hs hh
  have hu := Ico_subset_Icc_self hs
  have hp := fast (h.region s hu).toRoom (hh (right_mem_Icc.mpr hs.1))
    ((h.restrict hu).conditional (fun _ hx => hh hx))
  apply mem_nhdsWithin_of_mem_nhds
  filter_upwards [(hg s hu).eventually_const_lt (lt_trans (by norm_num : (0:ℝ)<21/10) hp)]
    with u hpos
  exact hpos.le

theorem surplus (h : Reach f T t) : 9/2 ≤ reserve (f t) (deriv f t) :=
  h.conditional h.forward

theorem speed (h : Reach f T t) : 21/10 < radial (f t) (deriv f t) :=
  fast (h.region t (right_mem_Icc.mpr h.time)).toRoom
    (h.forward t (right_mem_Icc.mpr h.time)) h.surplus

theorem small (h : Reach f T t) : ‖pair (f t)‖ < 9/8 :=
  (locked (h.region t (right_mem_Icc.mpr h.time)).toRoom
    (h.conserved t (right_mem_Icc.mpr h.time)) h.surplus).2.1

theorem progress (h : Reach f T t) : 47/10 + 21/10*(t-T) < ‖away (f t)‖ := by
  have hi := increase (p₀ := fun s => ‖away (f s)‖ - 21/10*s)
    h.time fun s hs => ⟨_,(radius_deriv (h.region s hs).toRoom (h.velocity s hs)).sub
      ((hasDerivAt_id' s).const_mul (21/10:ℝ)),by linarith only [(h.restrict hs).speed]⟩
  linarith only [hi,h.initial.dist]

end Reach

end Early

end Burrau

end ThreeBody.Space
