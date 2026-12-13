module

public import ThreeBody.JointBound
public import ThreeBody.ReleaseCompact

/-! # Uniform position and velocity control when all three distances stay positive -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

open Sundman

omit [InnerProductSpace ℝ E] in
lemma binding_cap (M : Masses) (hd : 0 < d) (hg : SeparatedBy d (distances Q)) :
    M.binding Q ≤ allForces M / d := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  rw [allForces,add_div,add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hd hg.1)
    (div_le_div_of_nonneg_left (by positivity) hd hg.2.1))
    (div_le_div_of_nonneg_left (by positivity) hd hg.2.2)

lemma v_limit (H : Contact M T q v) (ht : t ∈ Ico 0 T) (hd : 0 < d)
    (hg : SeparatedBy d (distances (q t))) : ‖v t‖ ≤ vmax M d := by
  obtain ⟨u,hu,G⟩ := H.before ht
  have hp := least_pos M
  have hh := binding_pos M (ordinary_triangle M (H.rank 0 (left_mem_Ico.mpr H.time)))
  have he := G.energy hu
  rw [Masses.energyOf] at he
  have hb := binding_cap M hd hg
  rw [vmax,Real.le_sqrt (norm_nonneg _) (by have := all_pos M;positivity),
    mul_comm (leastMass M),← div_div,le_div_iff₀ hp,mul_div_assoc]
  linarith only [speed_lower M (G.stationary hu),he,hh,hb]

def maxTravel (M : Masses) (h : ℝ) :=
  √(2*timeBound M h*(h*timeBound M h)/leastMass M)

theorem distance_from_start (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (ht : t ∈ Icc 0 T) : dist (q t) (q 0) ≤ maxTravel M h := by
  have hw : leastMass M * dist (q t) (q 0)^2 ≤ 2*t*(h*t) := by
    rcases ht.2.eq_or_lt with h₁|h₁
    · subst t
      simpa only [sub_zero,he] using H.to_end (left_mem_Ico.mpr H.time)
    rcases ht.1.eq_or_lt with h₂|h₂
    · simp [h₂.symm]
    rw [dist_eq_norm]
    simpa only [sub_zero,he] using H.displacement le_rfl h₂ h₁
  have hu := H.time_lt
  rw [he] at hu
  have hg := ht.2.trans hu.le
  have h₁ := timeBound_pos M hh
  have hl := least_pos M
  rw [maxTravel,Real.le_sqrt dist_nonneg (by positivity),le_div_iff₀' hl]
  exact hw.trans (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
    (mul_le_mul_of_nonneg_left hg hh.le) (mul_nonneg hh.le ht.1) (by positivity))

def stateCap (M : Masses) (h b d : ℝ) := max (maxTravel M h + b) (vmax M d)

theorem in_pool (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (hb : ‖q 0‖ ≤ b) (ht : t ∈ Ico 0 T) (hd : 0 < d) (hg : SeparatedBy d (distances (q t))) :
    phase q v t ∈ safeSet E d (stateCap M h b d) := by
  refine ⟨?_,hg⟩
  have ha := distance_from_start H hh he (Ico_subset_Icc_self ht)
  rw [dist_eq_norm] at ha
  rw [mem_closedBall,dist_eq_norm,sub_zero,Prod.norm_def]
  exact max_le_max ((norm_le_norm_sub_add _ _).trans (add_le_add ha hb)) (v_limit H ht hd hg)

end Edge

end ThreeBody.Release
