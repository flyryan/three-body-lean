module

public import ThreeBody.SpaceFlyoutClassical
public import ThreeBody.SpatialBurrauReverse

/-! # From two finite certificates to a unique classical solution on the whole line -/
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

/-- A half-line result, in ordinary time. The terminal observation can
occur earlier than S and can differ for the two directions. -/
structure Ray (M : Masses) (S d r L b v : ℝ) (f : ℝ → Triple3) (D : Set ℝ) : Prop where
  clear : ∀ t ≥ 0, t ∈ D ∧ Newton.Apart (f t) d
  distance : ∀ t ≥ S, r < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < L ∧
    b + v * (t-S) ≤ ‖offset M (f t)‖

/-- The only input from a finite computation is a certified prefix and
the inequalities at its final point. -/
theorem ray_of_leg (H : MaximalFlight M Q V D f)
    (he : M.energyOf Q V ≤ e) (hd : 0 < d)
    (hT : 0 ≤ T) (hS : T ≤ S)
    (hc : ∀ t ∈ Icc 0 T, t ∈ D ∧ Newton.Apart (f t) d)
    (h : Ready M L v j e (f T) (deriv f T))
    (hd' : d ≤ min (3*L) (floorRadius M j)) (hr : r ≤ floorRadius M j)
    (hb : b ≤ ‖offset M (f T)‖) :
    Ray M S d r L b v f D := by
  have ht := hc T (right_mem_Icc.mpr hT)
  have hl : Launch M L v j e f D T :=
    ⟨⟨_,he,H.flight⟩,ht.1,ht.2.ordinary hd,h⟩
  have ha := hl.escape H
  constructor
  · intro t ht'
    rcases le_total t T with hu|hu
    · exact hc _ ⟨ht',hu⟩
    exact ⟨ha.domain hu,(ha.separation t hu).weaken hd'⟩
  intro t hu
  have ht' := hS.trans hu
  have hv := mul_le_mul_of_nonneg_left (sub_le_sub_left hS t) h.test.pace.le
  exact ⟨hr.trans_lt (ha.binary t ht').1,(ha.binary t ht').2,
    (add_le_add hb hv).trans (ha.distance t ht')⟩

/-- Complete collision-free motion with a permanently bound pair.
The comparison curve needs only the classical equations on its own
open interval containing zero. -/
structure Permanent (M : Masses) (S d r L b v : ℝ) (Q V : Triple3) (f : ℝ → Triple3) : Prop where
  newton : Classical M Q V univ f
  unique : ∀ {D : Set ℝ} {g : ℝ → Triple3},
    IsOpen D → IsPreconnected D → 0 ∈ D → Classical M Q V D g → EqOn g f D
  clearance : ∀ t, Newton.Apart (f t) d
  bound : ∃ K : ℝ, ∀ t, ‖pair (f t)‖ ≤ K
  distances : ∀ t : ℝ, S ≤ |t| →
    r < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < L ∧
    b+v*(|t|-S) ≤ ‖offset M (f t)‖
  leaves : Tendsto (fun t => ‖offset M (f t)‖) atTop atTop ∧
    Tendsto (fun t => ‖offset M (f t)‖) atBot atTop

theorem permanent (hq : Sundman.ordinary Q) (hd : 0 < d) (hv : 0 < v)
    (ha : ∀ {D : Set ℝ} {f : ℝ → Triple3}, MaximalFlight M Q V D f →
      Ray M S d r L b v f D)
    (hb : ∀ {D : Set ℝ} {f : ℝ → Triple3}, MaximalFlight M Q (-V) D f →
      Ray M S d r L b v f D) :
    ∃! f : ℝ → Triple3, Permanent M S d r L b v Q V f := by
  obtain ⟨D,f,H⟩ := spatial M Q V hq
  obtain ⟨D',g,G⟩ := spatial M Q (-V) hq
  have both (t : ℝ) : t ∈ D ∧ Newton.Apart (f t) d ∧ (S ≤ |t| →
      r < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < L ∧
      b+v*(|t|-S) ≤ ‖offset M (f t)‖) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      obtain ⟨hm,hc⟩ := (ha H).clear t ht
      exact ⟨hm,hc,(ha H).distance t⟩
    obtain ⟨hs,hc⟩ := (hb G).clear (-t) (neg_nonneg.mpr ht)
    have hh := flip_future hq H G hs
    rw [neg_neg] at hh
    rw [abs_of_nonpos ht,hh.2]
    exact ⟨hh.1,hc,(hb G).distance (-t)⟩
  have hd' : D = univ := eq_univ_of_forall fun t => (both t).1
  subst D
  have hc t := (both t).2.1
  have hm := classical H hd hc
  have limit (x t : ℝ) (ht : max S ((x-b)/v + S) ≤ |t|) :
      x ≤ ‖offset M (f t)‖ := by
    have hy := (div_le_iff₀ hv).mp (show (x-b)/v ≤ |t|-S by
      linarith only [(max_le_iff.mp ht).2])
    linarith only [hy,((both t).2.2 (max_le_iff.mp ht).1).2.2]
  refine ⟨f,⟨hm,fun ho hp hz hg => hm.agree hd hc ho hp hz hg,hc,?_,
    fun t => (both t).2.2,?_,?_⟩,?_⟩
  · have hco : ContinuousOn (fun t => pair (f t)) (Icc (-S) S) :=
      fun t _ => (pair_cont.continuousAt.comp
        (H.flight.laws t (mem_univ _)).cont).continuousWithinAt
    obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hco
    refine ⟨max B L,fun t => ?_⟩
    rcases le_total |t| S with hl|hl
    · exact (hB t (abs_le.mp hl)).trans (le_max_left _ _)
    exact ((both t).2.2 hl).2.1.le.trans (le_max_right _ _)
  · apply Filter.tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_ge_atTop (max S ((x-b)/v+S))] with t ht
    exact limit x t (ht.trans (le_abs_self _))
  · apply Filter.tendsto_atTop.mpr
    intro x
    filter_upwards [eventually_le_atBot (-(max S ((x-b)/v+S)))] with t ht
    exact limit x t (by linarith only [ht,neg_le_abs t])
  · intro k hk
    exact funext fun t => hm.agree hd hc isOpen_univ isPreconnected_univ
      (mem_univ _) hk.newton (mem_univ t)

end Flyout

end ThreeBody.Space
