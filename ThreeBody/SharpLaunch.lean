module

public import ThreeBody.ShapeLaunch

/-! # Eliminating the coefficient from the improved shape inequality -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody
open Round

namespace Round

/-- The comparison holds right up to the positive root of the quadratic. -/
lemma ratio_bound {L a r : ℝ} (hr : 0 < r)
    (h : ∀ c : ℝ, 0 < c → cost L c ≤ multiplier a → c ≤ r) :
    multiplier a ≤ cost L r := by
  by_contra! hn
  have hc : ∀ᶠ x in 𝓝[>] r, cost L x < multiplier a :=
    ((cost_cont L).continuousWithinAt.tendsto.eventually (gt_mem_nhds hn))
  obtain ⟨x,hx,hh⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (s := Ioi r))).and hc).exists
  exact (show r < x from hx).not_ge (h x (hr.trans hx) hh.le)

def demand (a r : ℝ) := (multiplier a/r-(1+4*r))/(1+2*r)

theorem demand_le {L a r : ℝ} (hr : 0 < r) (h : multiplier a ≤ cost L r) :
    demand a r ≤ L-1 := by
  rw [demand,div_le_iff₀ (by positivity),sub_le_iff_le_add,div_le_iff₀ hr]
  unfold cost at h
  linarith only [h]

end Round

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {b : E} {T : ℝ}

def Masses.ratio (M : Masses) (Q V : Bodies E) :=
  M.shapeRate Q V / (M.light*(1-score Q)*M.inward Q V)

/-- Every coefficient below the stated quadratic threshold works. -/
theorem Collapse.improved (H : Collapse M Q b T V) {ρ : ℝ}
    (hρ : 0 < ρ) (h : cost (M.shapeScale Q V) ρ ≤ multiplier (score Q)) :
    M.light*ρ*(1-score Q)*M.inward Q V ≤ M.shapeRate Q V := by
  obtain ⟨_,q,v,A,rfl,rfl⟩ := H
  exact A.shape_bound_at (M.scale_ge _ _) (M.scale_bound _ _) le_rfl hρ h
    (left_mem_Ico.mpr A.time)

/-- The launch must satisfy one explicit inequality with no free coefficient. -/
theorem Collapse.ratio_test (H : Collapse M Q b T V) (hq : triangle Q)
    (hn : ¬Uniform.equilateral Q) (hd : 0 < M.inward Q V) :
    0 < M.ratio Q V ∧ multiplier (score Q) ≤ cost (M.shapeScale Q V) (M.ratio Q V) := by
  have hs := sub_pos.mpr ((score_range hq).2.lt_of_ne (mt (perfect hq).mp hn))
  have hp := mul_pos (mul_pos M.light_pos hs) hd
  have hr : 0 < M.ratio Q V := div_pos
    (div_pos (mul_pos M.factor_pos (H.shape_test hq hn))
      (mul_pos (by norm_num) (det_pos hq))) hp
  refine ⟨hr,ratio_bound hr fun c hc hk => ?_⟩
  rw [Masses.ratio,le_div_iff₀ hp]
  linarith only [H.improved hc hk]

theorem Collapse.demand_test (H : Collapse M Q b T V) (hq : triangle Q)
    (hn : ¬Uniform.equilateral Q) (hd : 0 < M.inward Q V) :
    demand (score Q) (M.ratio Q V) ≤ M.shapeScale Q V-1 := by
  obtain ⟨hr,h⟩ := H.ratio_test hq hn hd
  exact demand_le hr h

end ThreeBody
