module

public import Horizon.Marks

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

lemma jump_smul (x : V ℝ) (k : ℝ) (i j : Label) : jump (k • x) i j=k * jump x i j := by
  rw [←beam_gap (fun _ => 1),←beam_gap (fun _ => 1) x,beam_mul,beam_mul,mul_sub]

lemma Compass.marks {b : Row Label ℝ} {n : V ℝ} {r : ℝ} (h : Compass m u b x y n r k)
    (p : ∀ i, 0<m i) (a : Apart u) :
    Marks m u (row u x) (row u y) (row (force m u) x-k • row u x) k := by
  have t (i j : Label) := terms_at (u j-u i) (force m u j-force m u i) h.frame
    (row_iff.mp h.normal j i) (row_iff.mp (normal_at m h.normal) j i) (by
      intro e
      have w := (show j=i from of_not_not fun v => a j i v (sub_eq_zero.mp e))
      rw [w,sub_self]) (show _=k*_ by
        rw [←jump_row,←jump_row,h.eigen,jump_smul])
  refine ⟨p,a,?_,?_,h.groups,?_,?_,?_⟩
  · rw [tri_sub₃,tri_mul₃,diag2,mul_zero,sub_zero]
    exact h.independent
  · have e : act (grav m u) (row u y)=k • row u y := by rw [applied,h.eigen]
    rw [←applied m u x]
    exact perp p (grav_fair m u) e _
  · intro i j
    rw [len_sq,polar h.frame _ _ (row_iff.mp h.normal _ _),jump_row,jump_row,sq,sq]
  · intro i j
    rw [jump_sub,jump_row,jump_row];exact (t i j).1
  · intro i j
    rw [jump_sub,jump_row,jump_row];exact (t i j).2

lemma Marks.cross (h : Marks m u x y z k) (i j : Label) :
    ((chart m u i j).2-(chart m u i j).1^2) * (len (u j-u i)^2)^2 =
    (jump y i j*jump z i j)^2 := by
  have e := congrArg (·^2) (h.first i j)
  have d := h.second i j
  unfold spine at e
  unfold width at d
  linear_combination len (u j-u i)^2 * d - e + jump z i j^2*(h.length i j)

lemma Marks.straddle (h : Marks m u x y z k) (i j : Label) :
    mixed (chart m u i j) ↔ jump y i j≠0 ∧ jump z i j≠0 := by
  by_cases v : i=j
  · subst j
    simp [mixed,chart,profile,pairs,jump]
  have e := h.cross i j
  have p := len_pos (sub_ne_zero.mpr (h.apart j i (Ne.symm v)))
  have r := pow_pos (pow_pos p 2) 2
  rw [mixed,←sub_pos,← mul_pos_iff_of_pos_right r,e,sq_pos_iff,mul_ne_zero_iff]

lemma Marks.scale (h : Marks m u x y z k) (t : chart m u i j=g) (hg : mixed g) :
    jump x i j=(spine k g/width k g)*jump z i j := by
  subst g
  have w : 0<width k (chart m u i j) := by
    unfold width
    unfold mixed at hg
    nlinarith [sq_nonneg (k+(chart m u i j).1)]
  apply mul_right_cancel₀ ((h.straddle i j).mp hg).2
  rw [mul_assoc,←sq,←h.second,←mul_assoc,div_mul_cancel₀ _ w.ne',h.first]

end Horizon
