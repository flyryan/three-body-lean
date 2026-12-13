module

public import ThreeBody.ShapeLaunch
public import ThreeBody.UnequalLaunch

/-! # An exact unequal-mass example where the direction test alone fails

Perturb a uniform contraction by separating the two closest bodies
along their common side. The added momenta cancel. A common positive
multiplier then sets the energy to a value with two direct launches.
-/
@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace ThreeBody.Unequal
open Scalene (Plane xy)
open Round

def slow (s : ℝ) : Bodies Plane :=
  (xy 0 0,xy (-7459/7500*s) (-287/30000*s),xy (-2263/3750*s) (-10409/15000*s))

theorem sides_close (s : ℝ) :
    r12 Q (slow s) = -7459/7500*s ∧
    r23 Q (slow s) = -38129/60000*s ∧ r13 Q (slow s) = -5087/6000*s := by
  norm_num [r12,r23,r13,leftGap,rightGap,slow,Q,xy,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]
  constructor <;> ring

theorem slow_spin (s : ℝ) (x y : Plane) : M.angular Q (slow s) x y = 0 := by
  norm_num [Masses.angular,Masses.relative,M,Masses.total,components,Q,slow,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  ring

theorem slow_inward (s : ℝ) : M.inward Q (slow s) = 266867/13125*s := by
  norm_num [Masses.inward,Masses.relative,M,Masses.total,Q,slow,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  ring

theorem slow_kinetic (s : ℝ) : M.spread (slow s) = 12667356701/630000000*s^2 := by
  simp only [Masses.spread,Masses.relative,M,Masses.total,slow,xy,
    PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

theorem score_data : score Q = 588/625 ∧ half Q = 5/4 ∧ (sides Q).det = 49/100 := by
  have h := geometry
  rw [score_eq h.1,half_eq]
  simp only [Uniform.sumSq,Uniform.d12,Uniform.d23,Uniform.d13,h.2.1,h.2.2.1,h.2.2.2.1]
  have hh : M.factor*(sides Q).det = 63427/600 := area
  have hf : M.factor = 17*26*41/84 := by norm_num [Masses.factor,M,Masses.total]
  rw [hf] at hh
  norm_num
  linarith only [hh]

theorem slow_gain (s : ℝ) : gain Q (slow s) = 8477/1500000*s := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := geometry
  obtain ⟨ha,hb,hc⟩ := sides_close s
  rw [gain_distances,ha,hb,hc]
  simp only [Uniform.sumSq,Uniform.d12,Uniform.d23,Uniform.d13,h₁,h₂,h₃]
  ring

theorem slow_reading (s : ℝ) :
    Round.rate Q (slow s) = 16954/1953125*s ∧ M.shapeRate Q (slow s) = 1567553/1260000*s := by
  rw [Round.rate,Masses.shapeRate,score_data.2.1,score_data.2.2,slow_gain]
  norm_num [M,Masses.factor,Masses.total]
  constructor <;> ring

theorem shortfall (s : ℝ) :
    M.light*(1-score Q)*M.inward Q (slow s) - 4*M.shapeRate Q (slow s) =
      1870641461/1378125000*s := by
  rw [score_data.1,slow_inward,(slow_reading s).2]
  norm_num [M,Masses.light,Masses.total,min_def]
  ring

theorem too_slow {s : ℝ} (hs : 0 < s) (he : M.energyOf Q (slow s) ≤ 0)
    (b : Plane) (t : ℝ) : ¬Collapse M Q b t (slow s) := by
  intro H
  have h := H.shape_speed he
  linarith only [h,shortfall s,hs]

def multiplier := √((2*M.binding Q-35/4)/(12667356701/630000000))

lemma multiplier_pos : 0 < multiplier := by
  have h : 0 < 2*M.binding Q-35/4 := by linarith only [binding]
  unfold multiplier
  positivity

theorem target : M.energyOf Q (slow multiplier) = -35/8 := by
  have h : 0 < 2*M.binding Q-35/4 := by linarith only [binding]
  rw [Masses.energyOf,slow_kinetic,multiplier,sq_sqrt (by positivity)]
  ring

theorem exclusion_by_shape :
    M.energyOf Q (slow multiplier) = -35/8 ∧
      (∀ x y : Plane, M.angular Q (slow multiplier) x y = 0) ∧
      0 < M.inward Q (slow multiplier) ∧ 0 < Round.rate Q (slow multiplier) ∧
      ∀ b t, ¬Collapse M Q b t (slow multiplier) := by
  refine ⟨target,slow_spin _,?_,?_,too_slow multiplier_pos (by rw [target];norm_num)⟩
  · rw [slow_inward]
    have := multiplier_pos
    positivity
  rw [(slow_reading _).1]
  have := multiplier_pos
  positivity

theorem all_shortening :
    r12 Q (slow multiplier) < 0 ∧ r23 Q (slow multiplier) < 0 ∧
      r13 Q (slow multiplier) < 0 := by
  obtain ⟨ha,hb,hc⟩ := sides_close multiplier
  rw [ha,hb,hc]
  exact ⟨mul_neg_of_neg_of_pos (by norm_num) multiplier_pos,
    mul_neg_of_neg_of_pos (by norm_num) multiplier_pos,
    mul_neg_of_neg_of_pos (by norm_num) multiplier_pos⟩

/-- At the same centered energy and center velocity exactly two
launches do work. The rejected launch is distinct from both. -/
theorem alternatives :
    ∃ s t V W, 0 < s ∧ s < 1.11 ∧ 6.145 < t ∧
      slow multiplier ≠ V ∧ slow multiplier ≠ W ∧
      ∀ u U, (Collapse M Q (M.center (slow multiplier)) u U ∧ M.energyOf Q U = -35/8) ↔
        (u = s ∧ U = V) ∨ (u = t ∧ U = W) := by
  obtain ⟨s,t,V,W,h₁,h₂,h₃,_,_,_,h⟩ := diagram (M.center (slow multiplier))
  have hn := exclusion_by_shape.2.2.2.2
  refine ⟨s,t,V,W,h₁,h₂,h₃,?_,?_,h⟩
  · intro he
    exact hn _ s ((h _ _).mpr (Or.inl ⟨rfl,he⟩)).1
  intro he
  exact hn _ t ((h _ _).mpr (Or.inr ⟨rfl,he⟩)).1

end ThreeBody.Unequal
