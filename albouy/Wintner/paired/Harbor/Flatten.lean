module

public import Harbor.WorkBound
public import Harbor.Leash

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f)
include p

lemma Duo.speed_limit :
    Tendsto (fun t=>radius z t*len (w t)/t) atTop (𝓝 0) := by
  obtain ⟨M,h,a⟩:=p.power
  obtain ⟨C,k,d⟩:=leash p.work h a
  have m:= (p.little.mul_const (1+C)).add (fall (2*c))
  rw [zero_mul,zero_add] at m
  refine squeeze_zero' ?_ ?_ m
  · filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t s q
    exact div_nonneg (mul_nonneg s.le (len_ge _)) q.le
  filter_upwards [d,p.pos,eventually_gt_atTop (0:ℝ)] with t e s q
  have j : len (w t)^2 - 2*c/radius z t ≤ C := by
    rw [len_sq]
    exact (le_abs_self _).trans e
  have b : radius z t*len (w t)^2 ≤ radius z t*C + 2*c := by
    field_simp at j
    linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left
    (show len (w t) ≤ 1 + len (w t)^2 by nlinarith [sq_nonneg (len (w t)-1)]) s.le]

lemma Duo.mixed :
    Tendsto (fun t=> (z t ⬝ᵥ w t)/t) atTop (𝓝 0) := by
  have m:=p.speed_limit.const_mul 3
  rw [mul_zero] at m
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto
      (fun t=> -(3*(radius z t*len (w t)/t))) atTop (𝓝 0) by simpa using m.neg) m
  · filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t s q
    have h:= (abs_le.mp ((dot_bound (w t) (z t)).trans
      (mul_le_mul_of_nonneg_left (le_len _) (mul_nonneg (by norm_num) (len_ge _))))).1
    rw [dotProduct_comm]
    unfold radius
    field_simp
    linarith
  filter_upwards [p.pos,eventually_gt_atTop (0:ℝ)] with t s q
  have h:= (abs_le.mp ((dot_bound (w t) (z t)).trans
    (mul_le_mul_of_nonneg_left (le_len _) (mul_nonneg (by norm_num) (len_ge _))))).2
  rw [dotProduct_comm]
  unfold radius
  field_simp
  linarith

end Harbor
