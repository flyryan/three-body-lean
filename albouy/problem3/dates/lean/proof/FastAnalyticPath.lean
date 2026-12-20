import FastAnalyticIntegral

/-! The actual trajectory on a shrinking interval as an element of the continuous path space. -/
namespace Three.FastAnalytic
noncomputable section
open Filter Topology Set RealPhase TailKernel MvPolynomial
variable {σ : Type} [Fintype σ] {I : Set ℝ} {t s : ℝ}
variable {x : ℝ → σ → ℝ} {v : σ → MvPolynomial σ ℝ}


def family (x : ℝ → σ → ℝ) (t h : ℝ) (i : σ) : Seg := by
  classical
  let g : J → ℝ := fun r => x (t + h * r) i
  exact if c : Continuous g then ⟨g,c⟩ else 0

def base (x : ℝ → σ → ℝ) (t : ℝ) (i : σ) : Seg := ⟨fun _ => x t i,continuous_const⟩
def Fits (I : Set ℝ) (t h : ℝ) := ∀ r : J, t + h * r ∈ I

lemma small (q : I ∈ 𝓝 t) : ∀ᶠ h in 𝓝 (0:ℝ), Fits I t h := by
  obtain ⟨d,p,a⟩ := Metric.mem_nhds_iff.mp q
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) p] with h k r
  apply a
  rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,
    abs_of_nonneg r.property.1]
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at k
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) r.property.2) k

def Runs (v : σ → MvPolynomial σ ℝ) (I : Set ℝ) (x : ℝ → σ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ i, HasDerivAt (fun s => x s i) (eval (x t) (v i)) t

omit [Fintype σ] in
lemma family_eq (j : Runs v I x) (a : Fits I t s) (i : σ) (r : J) :
    family x t s i r = x (t+s*r) i := by
  have g : Continuous (fun r : J => x (t+s*r) i) := by
    apply continuous_iff_continuousAt.mpr
    intro k
    exact (j _ (a k) i).continuousAt.comp (f:=fun r : J => t+s*r) (by fun_prop)
  unfold family
  rw [dite_eq_left g]
  rfl

omit [Fintype σ] in
theorem shrinks (j : Runs v I x) (o : IsOpen I) (a : t ∈ I) :
    Tendsto (family x t) (𝓝 0) (𝓝 (base x t)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hh := half_pos he
  have b := (j t a i).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (x t i) hh)
  filter_upwards [small (o.mem_nhds a),small b] with s h k
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ hh.le).mpr ?_) (half_lt_self he)
  intro r
  rw [ContinuousMap.sub_apply,family_eq j h]
  change ‖x (t+s*r) i - x t i‖ ≤ _
  rw [←dist_eq_norm]
  exact (Metric.mem_ball.mp (k r)).le

end
end Three.FastAnalytic
