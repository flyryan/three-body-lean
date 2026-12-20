module

public import Harbor.Binary

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]

lemma remote_scale (m : ι→ℝ) (u : Row ι ℝ) (i j : ι) (Q : Row ι ℝ) (h : 0<t) :
    remote m u i (t⁻¹ • Q) j=t^2 • remote m u i Q j := by
  rw [remote,remote,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [toward,Pi.smul_apply,←smul_sub,Horizon.norm_scale _ (inv_pos.mpr h),
    smul_smul,mul_inv,inv_inv]
  congr 1
  field_simp

lemma Pair.tide (a : Pair u i j) (r : Exterior m I q v u) :
    ∃ K:ℝ,0<K ∧ ∀ᶠ t in atTop,
      ‖residual m u i j (q t)‖≤K*‖edge q i j t‖/t^3 := by
  obtain ⟨K,S,k,l⟩ := (beyond_smooth m u i).exists_lipschitzOnWith
  have b : Tendsto (fun t=>t⁻¹ • q t j) atTop (𝓝 (u i)) := by
    rw [←a.same]
    exact tendsto_pi_nhds.mp r.limit j
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [(r.limit.prodMk_nhds b).eventually k,
    (r.limit.prodMk_nhds (tendsto_pi_nhds.mp r.limit i)).eventually k,
    eventually_gt_atTop (0:ℝ)] with t hj hi ht
  have e:=l.dist_le_mul _ hj _ hi
  change dist (remote m u i (t⁻¹ • q t) j) (remote m u i (t⁻¹ • q t) i) ≤
    (K:ℝ)*dist (t⁻¹ • q t,t⁻¹ • q t j) (t⁻¹ • q t,t⁻¹ • q t i) at e
  rw [remote_scale _ _ _ _ _ ht,remote_scale _ _ _ _ _ ht,Prod.dist_eq,
      dist_self,max_eq_right dist_nonneg,dist_eq_norm,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos ht),dist_eq_norm,←smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)] at e
  unfold residual edge
  field_simp at e ⊢
  linarith [norm_nonneg (q t j - q t i)]

end Harbor
