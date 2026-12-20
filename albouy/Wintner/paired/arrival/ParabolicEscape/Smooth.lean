module

public import ParabolicEscape.Homogeneous

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

lemma smooth_along {d:Chart→ℝ} (e:ContDiffAt ℝ 2 d rays) :
    ContDiffAt ℝ 2 (fun x=>along (d x) x) rays := by
  have q:0<(d rays)^2+rays 3^2+rays 4^2 := by
    have i : rays 3=√2 := rfl
    rw [i]
    positivity
  have g : ContDiffAt ℝ 2 (fun x=>(d x)^2+x 3^2+x 4^2) rays := by fun_prop
  exact ((g.sqrt q.ne').pow 3).inv (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr q))

lemma smooth (a b c:ℝ) : ContDiffAt ℝ 2 (regular a b c) rays := by
  have p: ContDiffAt ℝ 2 near rays := by unfold near;fun_prop
  have q: ContDiffAt ℝ 2 far rays := by unfold far;fun_prop
  have l: ContDiffAt ℝ 2 left rays := p.mul (smooth_along p)
  have r: ContDiffAt ℝ 2 right rays := q.mul (smooth_along q)
  have w: ContDiffAt ℝ 2 (down a b c) rays :=
    ((contDiffAt_const.mul (smooth_along p)).add (contDiffAt_const.mul (smooth_along q))).add
      (contDiffAt_const.mul (smooth_along contDiffAt_const))
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [regular] <;> fun_prop

end ParabolicEscape
