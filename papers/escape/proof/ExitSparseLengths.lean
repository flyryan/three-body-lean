import ExitSparseScalar

/-! A common continuous ray, limiting ratios, and genuinely different observed values. -/
namespace Three.ExitSparse
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ→Triple} {i j : Edge} {r R : ℝ → ℝ} {a b₀ : ℝ} {n : ℕ}


def read (p : ℝ → Triple) (i : Edge) (t : ℝ) := ExitLength.readings (p t) i

lemma cont (i : Edge) : Continuous (fun x:Point=>RealPhase.dist x i) := by
  have a := ExitVariation.edge_cont i
  exact Real.continuous_sqrt.comp
    ((((a 0).mul (a 0)).add ((a 1).mul (a 1))).add ((a 2).mul (a 2)))

lemma values (c : Newton m I p u) (j₀ : ∀ᶠ t in atTop,t∈I) (e : s∈I) (i : Edge) :
    ContinuousOn (read p i) (Ici s) ∧ ∀ t≥s,0<read p i t := by
  have inside {t : ℝ} (k : s≤t) : t∈I := ExitEventually.after c.center j₀ e k
  constructor
  · intro t ht
    exact ((cont i).continuousAt.comp (c.project.first (inside ht)).continuousAt).continuousWithinAt
  · intro t ht
    exact lt_of_le_of_ne (Real.sqrt_nonneg _) ((c.project.ok _ (inside ht)) i).symm

lemma slope (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v)) (i : Edge) :
    Tendsto (fun t=>t⁻¹*read p i t) atTop (𝓝 (RealPhase.dist v i)) := by
  apply ((cont i).continuousAt.tendsto.comp l).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
  rw [Function.comp_apply,dist_smul,abs_of_pos (inv_pos.mpr a)]
  rfl

lemma bounds (h : Apart v) (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 v))
    (i j : Edge) : Tendsto (fun t=>read p i t/read p j t) atTop
      (𝓝 (RealPhase.dist v i/RealPhase.dist v j)) ∧ Tendsto (read p j) atTop atTop := by
  have d : 0 < RealPhase.dist v j :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (h j).symm
  constructor
  · apply ((slope l i).div (slope l j) (h j)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
    exact mul_div_mul_left _ _ (inv_ne_zero a.ne')
  · apply (Tendsto.atTop_mul_pos d tendsto_id (slope l j)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t a
    exact mul_inv_cancel_left₀ a.ne' _

end
end Three.ExitSparse
