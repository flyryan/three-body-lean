module

public import ParabolicEscape.Outline

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
variable {G:ℝ→Chart→Chart} {Y:Chart}

theorem orbit_limit (b:UnitPath h) :
    Tendsto (fun t=> t⁻¹ • orbit U A B Y h t) atTop (𝓝 U) := by
  have z := ((point_cont U A B Y b.1).continuousAt (x:=0)).tendsto.comp age_limit
  rw [point_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [←age_six p,scaled p]; rfl

lemma impulse_limit (c:Control G a) (b:UnitPath h) :
    Tendsto (impulse G h) atTop (𝓝 0) := by
  have u := (mean_cont 8 (c.cont _ b) c.pos.le) (0:ℝ) ⟨le_rfl,c.pos.le⟩
  have v : Tendsto age atTop (𝓝[Icc 0 a] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨age_limit,?_⟩
    filter_upwards [age_small c.pos] with t i
    exact Ioo_subset_Icc_self i.2
  have w:=((age_limit.pow 9).smul (u.tendsto.comp v)).const_smul (-6:ℝ)
  simp only [zero_pow (by decide : (9:ℕ)≠0),zero_smul,smul_zero] at w
  exact w

theorem flight_limit (c:Control G a) (b:UnitPath h) :
    Tendsto (flight U A Y G h) atTop (𝓝 U) := by
  have d := (((tendsto_const_nhds (x:=U)).add
    (((age_limit.pow 2).const_mul (2/3:ℝ)).smul_const A)).sub
    ((show Tendsto (fun t:ℝ=>t⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).smul_const Y)).add
    (impulse_limit c b)
  simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_smul,add_zero,sub_zero] at d
  exact d

theorem gap_limit (g:Outline K D U A B F) (b:UnitPath h) :
    Tendsto (fun t=>age t^4 * orbit U A B (F U) h t 0) atTop (𝓝 K) := by
  have d := (age_limit.pow 7).mul ((((continuous_apply 0).comp b.1).continuousAt
    (x:=0)).tendsto.comp age_limit)
  have u:=d.const_add K
  simp only [zero_pow (by decide : (7:ℕ)≠0),zero_mul,add_zero] at u
  exact u.congr' <| (eventually_gt_atTop 0).mono fun _ p=>(gap g p).symm

theorem last_limit (b:UnitPath h) (i:U 4=0) (j:A 4=0) (k:Y 4=0) :
    Tendsto (fun t=>orbit U A B Y h t 4) atTop (𝓝 (B 4)) := by
  have d:=(continuous_apply 4).continuousAt.tendsto.comp (leftover_small b)
  have z:=d.const_add (B 4)
  simp only [Pi.zero_apply,add_zero] at z
  simpa only [orbit,i,j,k,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_zero,add_zero,sub_zero,
    zero_add,Function.comp_def] using z

end ParabolicEscape
