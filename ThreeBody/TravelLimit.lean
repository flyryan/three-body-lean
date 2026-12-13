module

public import ThreeBody.TravelUnion

/-! # Continuous limiting positions at every finite end of a zero-spin stretch -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

/-- A noncollinear trajectory including its last measured positions.
No restriction is placed on the velocity function at that endpoint. -/
structure Arrival (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop
    extends Stretch M T q v where
  continuous : ContinuousOn q (Icc 0 T)

structure Alignment (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop
    extends Arrival M T q v where
  line : lineup (q T)

theorem Arrival.straight_displacement (H : Arrival M T q v)
    (hn : NoSpin M (q 0) (v 0)) (hf : M.Represents F)
    (ht : t ∈ Ico 0 T) (hs : T ≤ S) :
    leastMass M * dist (q T) (q t) ^ 2 ≤ (T-t)*moveCap M F (q 0) (v 0) S := by
  rw [dist_eq_norm]
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto
    ((((end_tendsto H.time H.continuous).sub_const (q t)).norm.pow 2).const_mul (leastMass M))
    ((hi.sub_const t).mul_const (moveCap M F (q 0) (v 0) S))
    (eventually_of_mem (Ioo_mem_nhdsLT ht.2) fun _ hu =>
      H.displacement hn hf ht.1 hu.2 hu.1 (hu.2.le.trans hs))

variable [CompleteSpace E]

theorem Stretch.position_limit (H : Stretch M T q v) (hn : NoSpin M (q 0) (v 0)) :
    ∃ X, Tendsto q (𝓝[<] T) (𝓝 X) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  let c := moveCap M F (q 0) (v 0) T / leastMass M
  have hm := least_pos M
  refine register_end H.time (show 0 < max 1 c from lt_max_of_lt_left one_pos) q ?_
  intro a b ha hb hab
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hab.le))
  rw [show c = moveCap M F (q 0) (v 0) T / leastMass M from rfl,
    ← mul_div_assoc,le_div_iff₀ hm,mul_comm (‖_‖^2)]
  exact H.displacement hn hf ha hb hab hb.le

theorem Stretch.close (H : Stretch M T q v) (hn : NoSpin M (q 0) (v 0)) :
    ∃ p, EqOn p q (Ico 0 T) ∧ Arrival M T p v := by
  obtain ⟨X,hX⟩ := H.position_limit hn
  let p := fun s => if s < T then q s else X
  have hp (s : ℝ) (hs : s < T) : p s = q s := ite_eq_left hs
  have hd (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivAt p (v s) s :=
    (H.speed s hs).congr_of_eventuallyEq (eventually_of_mem (gt_mem_nhds hs.2) hp)
  have he : ContinuousWithinAt p (Iio T) T := by
    have hw : p T = X := ite_eq_right (lt_irrefl T)
    unfold ContinuousWithinAt
    rw [hw]
    exact hX.congr' (eventually_of_mem self_mem_nhdsWithin fun s hs => (hp s hs).symm)
  refine ⟨p,fun s hs => hp s hs.2,
    ⟨H.time,fun s hs => by rw [hp s hs.2];exact H.rank s hs,
      hd,fun s hs => by rw [hp s hs.2];exact H.newton s hs⟩,?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with h|h
  · subst s
    exact he.insert.mono (fun u hu => hu.2.eq_or_lt)
  exact (hd s ⟨hs.1,h⟩).continuousAt.continuousWithinAt

end ThreeBody.Release
