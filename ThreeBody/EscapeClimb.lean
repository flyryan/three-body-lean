module

public import ThreeBody.EscapeClimbRate

/-! # Closing the barrier strictly up to height two thirds -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

def marginQ : ℝ := 6533/30800

namespace Guard
variable (H : Guard a b Y Q h T)
include H

lemma speed_lower (ht : t ∈ Icc 0 T) :
    (77/20)^2-16 + 8/floorD (Y t) ≤ Q t^2 := by
  let f (r : ℝ) := Q r^2 - 8/floorD (Y r)
  have hh : f 0 ≤ f t := by
    apply increasing ht.1
    intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    have := H.height hi
    have := H.Q_pos hi
    have hd := floor_pos (Y r)
    refine ⟨_,H.direct_speed hi,mul_nonneg (by positivity) (sub_nonneg.mpr ?_)⟩
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le (H.d_lower hi) 3)
  unfold f at hh
  rw [H.Q0,H.Y0,floor_start] at hh
  linarith only [hh]

lemma inverse_floor (ht : t ∈ Icc 0 T) : 100/77 < 1/floorD (Y t) := by
  rw [lt_div_iff₀ (floor_pos _)]
  linarith only [H.d_upper ht]

lemma cut_speed (ht : t ∈ Icc 0 T) : 9 + marginQ < Q t^2 := by
  unfold marginQ
  have h8 : 8 / floorD (Y t) = 8 * (1/floorD (Y t)) := by ring
  linarith only [H.speed_lower ht,H.inverse_floor ht,h8]

lemma force_upper (ht : t ∈ Icc 0 T) :
    (a t^2+3*Y t^2)/sep (a t) (Y t)^3 ≤ 4/floorD (Y t) := by
  have hp := floor_pos (Y t)
  have hd := H.pos _ ht
  have ha : a t^2+3*Y t^2 ≤ 4*floorD (Y t)^2 := by
    rw [floor_sq]
    linarith only [H.base_upper ht]
  calc
    _ ≤ 4*floorD (Y t)^2/floorD (Y t)^3 :=
      (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ sep (a t) (Y t)^3)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hp.le (H.d_lower ht) 3))
    _ = _ := by field_simp

lemma push (ht : t ∈ Icc 0 T) :
    0 < a t^2*(Q t^2 - 2/a t^4 - (a t^2+3*Y t^2)/sep (a t) (Y t)^3) := by
  have ha : (7/9)^2 ≤ a t^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by norm_num) (H.base ht) 2
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num) ha
  apply mul_pos (sq_pos_of_ne_zero (H.nonzero ht))
  have h8 : 8/floorD (Y t) = 8 * (1/floorD (Y t)) := by ring
  have h4 : 4/floorD (Y t) = 4 * (1/floorD (Y t)) := by ring
  linarith only [H.speed_lower ht,H.inverse_floor ht,H.force_upper ht,hx,h8,h4]

lemma thrust_nonneg (ht : t ∈ Icc 0 T) : 0 ≤ thrust a b Y Q t := by
  have hz : thrust a b Y Q 0 = 0 := by simp [thrust,vx,H.b0,H.Y0]
  rw [← hz]
  apply increasing ht.1
  intro r hr
  have hi := Icc_subset_Icc_right ht.2 hr
  exact ⟨_,H.dthrust hi,(H.push hi).le⟩

end Guard

namespace Rising
variable (H : Rising a b Y Q h T)
include H

/-- If a rising segment stays below the cut then the full comparison
holds on it, with no independent horizontal lower bound assumed. -/
lemma guard_of_low (hY : ∀ t ∈ Icc 0 T, Y t ≤ 2/3) : Guard a b Y Q h T := by
  refine ⟨H,hY,?_⟩
  apply tangent_barrier (x := fun t => a t^2) (P := thrust a b Y Q)
      (fun _ ht => H.dwall ht) (fun _ _ => sq_nonneg _) (by simp [wall,H.a0,H.Y0])
  intro t ht hw
  have Ht : Guard a b Y Q h t :=
    ⟨H.shorten ht.2.le,fun _ h => hY _ (Icc_subset_Icc_right ht.2.le h),hw⟩
  have hi := right_mem_Icc.mpr ht.1
  exact ⟨Ht.thrust_nonneg hi,_,Ht.push hi,Ht.dthrust hi⟩

lemma initial (ht : t ∈ Icc 0 T) (hY : Y t ≤ 2/3) : Guard a b Y Q h t :=
  (H.shorten ht.2).guard_of_low fun _ h =>
    (H.climb (Icc_subset_Icc_right ht.2 h) ht h.2).trans hY

end Rising

end ThreeBody.Release.Escape
