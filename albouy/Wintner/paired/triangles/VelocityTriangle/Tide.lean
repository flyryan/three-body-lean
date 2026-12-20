module

public import VelocityTriangle.Expansion

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- Keep the first spatial derivative. General limiting triangles need
    the extra term of size t^(-7/3) in the physical acceleration. -/
structure Expansion (F:Chart→Chart) (U A W:Chart) : Prop where
  smooth : ContDiffAt ℝ 2 F U
  first : HasDerivAt (fun t:ℝ=>F (U+t • A)) W 0

theorem Expansion.small (p:Expansion F U A W) :
    Tendsto (fun s:ℝ=>(s^3)⁻¹ • (F (U+s^2 • A)-s^2 • W-F U)) (𝓝[>] 0) (𝓝 0) := by
  have u : ContDiffAt ℝ 2 (fun t:ℝ=>F (U+t • A)-t • W) 0 :=
    (ContDiffAt.comp (f:=fun t:ℝ=>U+t • A) _ (by simpa using p.smooth)
      (by fun_prop)).sub (by fun_prop)
  have v : HasDerivAt (fun t:ℝ=>F (U+t • A)-t • W) 0 0 := by
    have c:=p.first.sub ((hasDerivAt_id' (0:ℝ)).smul_const W)
    rw [one_smul,sub_self] at c
    exact c
  simpa only [zero_smul,add_zero,sub_zero] using cancels u v

theorem residual_limit (B C L Y:Chart) (p:Expansion F U A W) (b:UnitPath h) :
    Tendsto (fun s=>residual F U A B C L Y W s (h s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨J,M,n,k⟩:=(p.smooth.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
  have v : Tendsto (fun s:ℝ => U+s^2 • A) (𝓝[>] 0) (𝓝 U) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun s:ℝ=>U+s^2 • A) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0)
  have w : Tendsto (fun s=>projected U A B C L Y s (h s)) (𝓝[>] 0) (𝓝 U) := by
    simpa [ContinuousWithinAt] using
      (projected_cont U A B C L Y b.1).continuousWithinAt (x:=0) (s:=Ioi 0)
  let j:=fun s=>shift (B+extra C L s) Y s+s^6 • h s
  have z : Tendsto j (𝓝[>] 0) (𝓝 0) := by
    have hh:=b.1
    have m:Continuous (fun s:ℝ=>s*Real.log s):=Real.continuous_mul_log
    have l : Continuous j := by dsimp only [j,shift]; fun_prop
    simpa [ContinuousWithinAt,j] using l.continuousWithinAt (x:=0) (s:=Ioi 0)
  have q : Tendsto (fun s=> (J:ℝ)*‖j s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using z.norm.const_mul (J:ℝ)
  have r:=q.add p.small.norm
  rw [norm_zero,add_zero] at r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (.of_forall fun _=>norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,w.eventually n,v.eventually n] with s r i l
  change 0<s at r
  refine (norm_le_norm_sub_add _ ((s^3)⁻¹ • (F (U+s^2 • A)-s^2 • W-F U))).trans ?_
  apply add_le_add_left
  rw [residual,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,←dist_eq_norm]
  have t:=k.dist_le_mul _ i _ l
  have hh : dist (projected U A B C L Y s (h s)) (U+s^2 • A) =
      |s|^3*‖j s‖ := by
    rw [projected,point,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_pow]
  rw [hh] at t
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0≤(|s|^3)⁻¹)).trans ?_
  exact le_of_eq (by rw [abs_of_pos r];field_simp)

end VelocityTriangle
