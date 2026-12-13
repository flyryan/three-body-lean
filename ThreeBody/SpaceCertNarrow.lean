module

public import ThreeBody.SpaceCertBracket

/-! # Rational brackets can make the uniform variation as small as needed -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {u t s q T ε : ℝ}
  {l r : ℚ} {N : ℕ}

lemma narrow_bracket (hu : |u| < 1) {d : ℝ} (hd : 0 < d) :
    ∃ l r : ℚ, (l:ℝ) < u ∧ u < (r:ℝ) ∧ edgeBound l r < 1 ∧ stateVariation l r < d := by
  let b : ℝ × ℝ → ℝ := fun p => max |p.1| |p.2|
  let w : ℝ × ℝ → ℝ := fun p => 3 * (p.2 - p.1) / (1-b p)^2
  have hb : Continuous b := by unfold b; fun_prop
  have ht : b (u,u) < 1 := by simpa [b] using hu
  have hw : ContinuousAt w (u,u) := by
    have hn : (1-b (u,u))^2 ≠ 0 := pow_ne_zero _ (sub_pos.mpr ht).ne'
    exact (show ContinuousAt (fun p : ℝ × ℝ => 3 * (p.2-p.1)) (u,u) by fun_prop).div
      ((continuousAt_const.sub hb.continuousAt).pow 2) hn
  have h : ∀ᶠ p in 𝓝 (u,u), b p < 1 ∧ w p < d :=
    (hb.continuousAt.eventually (gt_mem_nhds ht)).and
      (hw.eventually (gt_mem_nhds (show w (u,u) < d by simpa [w] using hd)))
  obtain ⟨η,hη,he⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨l,hl,hlu⟩ := exists_rat_btwn (show u-η < u by linarith)
  obtain ⟨r,hur,hr⟩ := exists_rat_btwn (show u < u+η by linarith)
  refine ⟨l,r,hlu,hur,he (y := ((l:ℝ),(r:ℝ))) ?_⟩
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,abs_lt]
  constructor <;> constructor <;> linarith

lemma stateRadius_tendsto (hq : edgeBound l r < 1) :
    Tendsto (stateRadius l r) atTop (𝓝 (stateVariation l r)) := by
  have he := (seriesRemainder_tendsto (edge_nonneg l r) hq).add_const (stateVariation l r)
  rw [zero_add] at he
  exact he

end ThreeBody.Space
