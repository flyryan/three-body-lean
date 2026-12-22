/-!
# A sufficient speed for complete separation

Let d be less than half the shortest initial distance. Inside the region
where all separations exceed d (1 + t), the acceleration of each body
is at most A / (1 + t)² with A = G (m₁ + m₂ + m₃) / d². The total error
in any free relative position is therefore at most 2 A t. A transverse
speed large enough to leave this margin prevents a first exit.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Scatter

open ThreeBody.Release

variable {M : Masses} {P V : Triple3} {d t T : ℝ} {X U : E}

def gap (P : Triple3) := min ‖a P‖ (min ‖b P‖ ‖c P‖)

lemma positive (P : Triple3) : 0 < gap P ↔ Sundman.ordinary P := by
  simp only [gap,lt_min_iff,norm_pos_iff,ordinary_edges,a,b,c]

lemma continuous_gap : Continuous gap := by
  unfold gap a b c
  fun_prop

def cost (M : Masses) (d : ℝ) := M.G * (M.total * (1 / d^2))

lemma nonneg (M : Masses) (d : ℝ) : 0 ≤ cost M d :=
  mul_nonneg M.grav.le (mul_nonneg M.total_pos.le (by positivity))

lemma pull_le {r : ℝ} (hr : 0 < r) (h : r ≤ ‖X‖) :
    ‖pull X‖ ≤ 1/r^2 := by
  have hx := hr.trans_le h
  rw [pull,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ = 1/‖X‖^2 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hr.le h 2)

/-- One bound for all three components, with the maximum norm on triples. -/
lemma force (M : Masses) (hr : 0 < d) (h : d ≤ gap P) :
    ‖M.accel P‖ ≤ cost M d := by
  obtain ⟨u,v,w⟩ := le_min_iff.mp h |>.imp_right le_min_iff.mp
  unfold a at u
  unfold b at v
  unfold c at w
  rw [norm_sub_rev] at w
  have A := pull_le hr u
  have B := pull_le hr v
  have C := pull_le hr w
  simp only [Masses.accel,Prod.norm_def,max_le_iff,cost,norm_smul,Real.norm_eq_abs,
    abs_of_pos M.grav]
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have bound := show (0:ℝ) ≤ 1/d^2 by positivity
  refine ⟨mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) M.grav.le⟩
  all_goals
    simp only [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos h₁,abs_of_pos h₂,abs_of_pos h₃,
      Masses.total]
    nlinarith only [mul_nonneg h₁.le bound,mul_nonneg h₂.le bound,mul_nonneg h₃.le bound,
      mul_le_mul_of_nonneg_left A h₁.le,mul_le_mul_of_nonneg_left A h₂.le,
      mul_le_mul_of_nonneg_left B h₂.le,mul_le_mul_of_nonneg_left B h₃.le,
      mul_le_mul_of_nonneg_left C h₁.le,mul_le_mul_of_nonneg_left C h₃.le]

/-- With the radial product fixed, this is a lower bound on relative speed. -/
def Fast (M : Masses) (d : ℝ) (X U : E) : Prop :=
  2*d < ‖X‖ ∧ 2*(d+2*cost M d)^2 + (⟪X,U⟫/d)^2 ≤ ‖U‖^2

structure Swift (M : Masses) (d : ℝ) (P V : Triple3) : Prop where
  pos : 0 < d
  first : Fast M d (a P) (a V)
  second : Fast M d (b P) (b V)
  third : Fast M d (c P) (c V)

lemma Fast.neg (h : Fast M d X U) : Fast M d X (-U) := by
  simpa only [Fast,norm_neg,inner_neg_right,neg_div,neg_sq] using h

lemma Swift.neg (h : Swift M d P V) : Swift M d P (-V) := by
  have reverse {x y : E} : -x - -y = -(x-y) := by abel
  refine ⟨h.pos,?_,?_,?_⟩
  · simpa only [a,Prod.fst_neg,Prod.snd_neg,reverse] using h.first.neg
  · simpa only [b,Prod.fst_neg,Prod.snd_neg,reverse] using h.second.neg
  · simpa only [c,Prod.fst_neg,Prod.snd_neg,reverse] using h.third.neg

lemma Fast.free (hp : 0 < d) (h : Fast M d X U) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < ‖X+t • U‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have h₀ := pow_lt_pow_left₀ h.1 (by positivity) (show 2 ≠ 0 by decide)
  have h₁ := mul_le_mul_of_nonneg_left h.2 (sq_nonneg t)
  have h₂ := sq_nonneg (d+t*(⟪X,U⟫/d))
  have hr : d*(⟪X,U⟫/d) = ⟪X,U⟫ := mul_div_cancel₀ _ hp.ne'
  linear_combination h₀ + h₁ + h₂ + sq_nonneg (d-(d+2*cost M d)*t) +
    sq_nonneg d + 2*t*hr

lemma Swift.free (h : Swift M d P V) (t : ℝ) :
    d*(1+t)+2*(cost M d*t) < gap (P+t • V) := by
  have step (x y u v : E) : x+t • u - (y+t • v) = (x-y)+t • (u-v) := by module
  simpa only [gap,lt_min_iff,a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    step] using And.intro (h.first.free h.pos t)
      (And.intro (h.second.free h.pos t) (h.third.free h.pos t))

lemma Swift.initial (h : Swift M d P V) : d < gap P := by simpa using h.free 0

lemma nearby (P Q : Triple3) : gap Q ≤ gap P + 2*‖Q-P‖ := by
  have edge {p q u v : E} (x : ‖q-p‖ ≤ ‖Q-P‖) (y : ‖v-u‖ ≤ ‖Q-P‖) :
      ‖q-v‖ ≤ ‖p-u‖ + 2*‖Q-P‖ := by
    have e : q-v = p-u + ((q-p)-(v-u)) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      ((norm_sub_le _ _).trans (by linarith)))
  have x := norm_fst_le (Q-P)
  have y := (norm_fst_le (Q-P).2).trans (norm_snd_le _)
  have z := (norm_snd_le (Q-P).2).trans (norm_snd_le _)
  unfold gap
  rw [← min_add_add_right,← min_add_add_right]
  exact min_le_min (edge y x) (min_le_min (edge z y) (edge x z))

end ThreeBody.Space.Sides.Scatter
end
end
