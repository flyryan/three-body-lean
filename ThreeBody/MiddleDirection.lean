module

public import ThreeBody.TurningSide

/-! # Every direct fall obeys a mass-independent turning rule -/
@[expose] public section
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace ThreeBody
open Round Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E} {b : E}

theorem Fall.turn_bound (H : Fall M T q v)
    (hf : threshold M (score (q 0)) < offset M (q 0)) :
    impulse M (q 0) (v 0) < 0 := by
  have G := Axis.of_fall H
  have hz := score_range (H.rank _ (left_mem_Ico.mpr H.time))
  have hc : target M ≤ threshold M (score (q 0)) := by
    rw [← threshold_one]
    exact threshold_anti M hz ⟨zero_lt_one,le_rfl⟩ hz.2
  exact opposite G.continuous.1 G.continuous.2
    (fun _ hs => (G.equations hs).1) (fun _ hs => (G.equations hs).2)
    (fun _ hs => slope_nonneg (H.rank _ (Ioo_subset_Ico_self hs)))
    (fun _ hs hh => (above_threshold hz (H.rank _ (Ioo_subset_Ico_self hs))
      (H.score_mono (left_mem_Ico.mpr H.time) (Ioo_subset_Ico_self hs) hs.1.le) hh).le)
    H.time (Axis.limit H) hc hf

/-- The direction depends only on the relative positions and velocities.
For the directed side 2 to 3, a positive sign would mean turning toward
body one. Translation and purely radial velocity do not affect this sign. -/
def Axis.direction (Q V : Bodies E) :=
  turn (x Q) (Q.1-Q.2.1) (x V)

lemma Axis.direction_eq (M : Masses) (Q V : Bodies E) :
    turn (x Q) (y M Q) (x V) = (M.m₂+M.m₃)*direction Q V := by
  simp only [direction,turn,y,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

theorem Collapse.side_test (H : Collapse M Q b T V)
    (h : ForcesTurn M.m₂ M.m₃ (d12 Q) (d23 Q) (d13 Q)) :
    direction Q V < 0 := by
  obtain ⟨_,q,v,G,rfl,rfl⟩ := H
  have hq := G.rank _ (left_mem_Ico.mpr G.time)
  have hh := G.turn_bound ((threshold_iff M hq).mpr h)
  unfold impulse momentum at hh
  rw [div_lt_iff₀ (sqrt_pos.mpr (positive M hq)),zero_mul,direction_eq] at hh
  exact neg_of_mul_neg_right hh (add_pos M.h₂ M.h₃).le

/-- The 2-3 side has intermediate length and body one is nearer body
three. The relative velocity of body three must point strictly away
from body one in the component perpendicular to the 2-3 side. -/
theorem Collapse.middle_side (H : Collapse M Q b T V)
    (ha : d23 Q ≤ d12 Q) (hb : d13 Q ≤ d23 Q) (hc : d13 Q < d12 Q) :
    direction Q V < 0 :=
  H.side_test (Axis.between M.h₂ M.h₃ ha hb hc)

theorem Collapse.middle_nonradial (H : Collapse M Q b T V)
    (ha : d23 Q ≤ d12 Q) (hb : d13 Q ≤ d23 Q) (hc : d13 Q < d12 Q)
    (a : ℝ) : rightGap V ≠ a • rightGap Q := by
  intro hv
  have hh := H.middle_side ha hb hc
  rw [direction,turn,x,x,hv,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

end ThreeBody
