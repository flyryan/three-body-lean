module

public import VelocityTriangle.Tide

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

lemma residual_cont_zero (B C L Y:Chart) (f : Expansion F U A W) (b : UnitPath h) :
    ContinuousWithinAt (fun t=>residual F U A B C L Y W t (h t)) (Ici 0) 0 := by
  have seteq : Ici (0:ℝ)=insert 0 (Ioi 0) := by ext t; simp [le_iff_eq_or_lt,eq_comm]
  rw [seteq,continuousWithinAt_insert_self,ContinuousWithinAt,residual_zero]
  exact residual_limit B C L Y f b

theorem regular_local (B C L Y:Chart) (f : Expansion F U A W) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), Local (residual F U A B C L Y W) (1/40) (1/8) s := by
  obtain ⟨J,M,n,k⟩:=(f.smooth.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
  have z:=residual_cont_zero B C L Y f (h:=fun _=>0) ⟨continuous_const,by simp⟩
  have bound:∀ᶠ s:ℝ in 𝓝 0, (J:ℝ)*|s|^6≤1/40 :=
    (show Continuous (fun s:ℝ=>(J:ℝ)*|s|^6) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num))
  have w:=projected_near A B C L Y (U:=U) (M:={v|ContDiffAt ℝ 2 F v})
    (f.smooth.eventually (by norm_num))
  have j:=z.norm.eventually (ge_mem_nhds (show ‖residual F U A B C L Y W 0 0‖<1/8 by simp))
  filter_upwards [j,bound.filter_mono nhdsWithin_le_nhds,
    (projected_near A B C L Y n).filter_mono nhdsWithin_le_nhds,w.filter_mono nhdsWithin_le_nhds]
      with s i v p g
  refine ⟨?_,fun x y ex ey=>(lip k (p x ex) (p y ey)).trans
    (mul_le_mul_of_nonneg_right v dist_nonneg),i⟩
  intro h b
  by_cases m : s=0
  · subst s;exact residual_cont_zero B C L Y f b
  have e : ContDiffAt ℝ 2 F (projected U A B C L Y s (h s)) := g (h s) (b.2 s)
  exact ContinuousAt.continuousWithinAt <|
    ((continuousAt_id.pow 3).inv₀ (pow_ne_zero _ m)).smul
      (((e.continuousAt.comp (f:=fun r=>projected U A B C L Y r (h r)) (projected_cont U A B C L Y b.1).continuousAt).sub
        ((continuousAt_id.pow 2).smul continuousAt_const)).sub continuousAt_const)

end VelocityTriangle
