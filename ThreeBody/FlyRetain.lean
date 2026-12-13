module

public import ThreeBody.FlyNudge
public import ThreeBody.EscapePair

/-! # A late change of inner angular momentum survives uniformly for all future times -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

def strength (B : ℝ) := max (Pair.budget (allowance B)) (nudgeCost B)
def runway (B : ℝ) := max (10000 * allowance B) (Drift.threshold (strength B))

lemma strength_one (hB : 1 ≤ B) : 1 ≤ strength B :=
  (Pair.budget_one (allowance_one hB)).trans (le_max_left _ _)

structure LaunchBound (B : ℝ) (p : Phase) : Prop where
  departs : Leaving p
  energy : |Lift.energy p| ≤ B
  speed : ‖Lift.speed p‖ ≤ B
  high : runway B + 20 ≤ height p

lemma LaunchBound.envelope (G : LaunchBound B (z 0)) (hB : 1 ≤ B) (H : Run z T) :
    Envelope (allowance B) (runway B) T z :=
  H.envelope G.departs hB G.energy G.speed G.high

theorem retain (hB : 1 ≤ B) (hδ : 0 < δ) (hT : 0 ≤ T)
    (H : Run z T) (K : Run w T) (G : LaunchBound B (z 0)) (Lw : LaunchBound B (w 0))
    (N : Nudge B δ (z 0) (w 0)) :
    δ/2 ≤ momentum (z T) - momentum (w T) := by
  have ha : nudgeCost B * δ ≤ strength B * δ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
  have hn := mul_nonneg (zero_le_one.trans (strength_one hB)) hδ.le
  have hd := comparison_at (A := strength B) (allowance_one hB)
    (le_max_left _ _) (le_max_left _ _) (G.envelope hB H) (Lw.envelope hB K)
    (N.osc_le.trans ha) (by rw [N.inner_eq,sub_self,abs_zero];exact hn)
    (by rw [norm_sub_rev];exact N.vel_le.trans ha) (by rw [N.outer_eq,sub_self,norm_zero];exact hn)
  have hr : Drift.threshold (strength B) ≤ runway B := le_max_right _ _
  have he := drift_bound (strength_one hB) hr hδ hT hd
  have hb := (abs_le.mp (he.1.trans he.2)).1
  linarith only [N.change,hb]

theorem retained_eventually (hB : 1 ≤ B) (hδ : 0 < δ) (Z : Future z) (W : Future w)
    (G : LaunchBound B (z 0)) (K : LaunchBound B (w 0))
    (N : Nudge B δ (z 0) (w 0)) (hj : ∀ t ≥ 0, ¬ secure (z t)) :
    ∀ᶠ t in atTop, secure (w t) := by
  have hz := (Z.diverges G.departs).const_div_atTop 2000
  have hw := (W.diverges K.departs).const_div_atTop 2000
  have hp : (0:ℝ) < δ/4 := by positivity
  filter_upwards [eventually_ge_atTop 0,hz.eventually (gt_mem_nhds hp),
    hw.eventually (gt_mem_nhds hp)] with t ht h₁ h₂
  have hr := retain hB hδ ht (Z.part t) (W.part t) G K N
  have h₃ : |momentum (z t)| < δ/4 := (le_of_not_gt (hj _ ht)).trans_lt h₁
  refine lt_trans h₂ ?_
  linarith only [hr,h₃,le_abs_self (momentum (z t)),neg_le_abs (momentum (w t))]

end ThreeBody.Release.Escape.Lift
