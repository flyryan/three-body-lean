module

public import Harbor.Curvature
public import Harbor.Rate

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f) (s : Tendsto (swing z w (radius z)) atTop (𝓝 0))
include p s

lemma Duo.down :
    ∀ᶠ t in atTop,bend z w f c t < -c/2 := by
  have m:=p.mass
  exact (p.bend_limit s).eventually (gt_mem_nhds (by linarith))

lemma Duo.rising : ∀ᶠ t in atTop,0<radial z w t := by
  have m:=p.mass
  have y : ∀ᶠ t in atTop, 0 < -(bend z w f c t / radius z t^2) := by
    filter_upwards [p.pos,p.down s] with t a k
    exact neg_pos.mpr (div_neg_of_neg_of_pos (by linarith) (by positivity))
  obtain ⟨b,h⟩:= strict (e:=fun t=>-radial z w t) (p.bending.mono fun _ k=>k.neg) y
  filter_upwards [eventually_ge_atTop b] with t k
  have l : 0≤radial z w (t+1) := by
    refine upward p.rad (p.pos.mono fun _ i=>i.le) ?_
    filter_upwards [eventually_ge_atTop (t+1)] with u a
    have k':=k.trans (le_add_of_nonneg_right zero_le_one)
    exact neg_le_neg_iff.mp (h.monotoneOn k' (k'.trans a) a)
  exact lt_of_le_of_lt l (neg_lt_neg_iff.mp (h k (by exact k.trans (by linarith)) (by linarith)))

lemma Duo.escape : Tendsto (radius z) atTop atTop := by
  obtain ⟨b,h⟩:=strict p.rad (p.rising s)
  have k (M : ℝ) : ∃ t>b,M ≤ radius z t := by
    by_contra! bad
    have j : 0<M := by
      obtain ⟨t,i,l⟩:=((eventually_gt_atTop b).and p.pos).exists
      exact l.trans (bad _ i)
    have m:=p.mass
    have nil : 0≤ -c/2/M^2 := by
      apply upward p.bending ((p.rising s).mono fun _ i=>i.le)
      filter_upwards [eventually_gt_atTop b,p.down s,p.pos] with t a g n
      apply (div_le_div_of_nonneg_right g.le (sq_nonneg _)).trans
      rw [div_le_div_iff₀ (sq_pos_of_pos n) (sq_pos_of_pos j)]
      exact mul_le_mul_of_nonpos_left (by gcongr; exact (bad _ a).le) (by linarith)
    exact not_lt_of_ge nil (div_neg_of_neg_of_pos (by linarith) (by positivity))
  apply tendsto_atTop.2
  intro M
  obtain ⟨t,r,w⟩:=k M
  exact eventually_atTop.2 ⟨t,fun u a=>w.trans (h.monotoneOn r.le (r.le.trans a) a)⟩

end Harbor
