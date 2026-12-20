module

public import ParabolicEscape.Outside

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u A B Y x y : E} {F : E→E} {a d s t : ℝ} {h : ℝ→E}

structure Local (G:ℝ→E→E) (k e s:ℝ) : Prop where
  cont : ∀ h : ℝ→E, UnitPath h →
    ContinuousWithinAt (fun t=>G t (h t)) (Ici 0) s
  lip : ∀ x y, ‖x‖≤1 → ‖y‖≤1 → dist (G s x) (G s y) ≤ k * dist x y
  bound : ‖G s 0‖ ≤ e

lemma effect_cont_zero (B Y:E) (f : Flat F u A) (b : UnitPath h) :
    ContinuousWithinAt (fun t=>effect F u A B Y t (h t)) (Ici 0) 0 := by
  have seteq : Ici (0:ℝ)=insert 0 (Ioi 0) := by ext t; simp [le_iff_eq_or_lt,eq_comm]
  rw [seteq,continuousWithinAt_insert_self,ContinuousWithinAt,effect_zero]
  exact effect_limit B Y f b

theorem external (B Y:E) (f : Flat F u A) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), Local (effect F u A B Y) (1/40) (1/4) s := by
  obtain ⟨K,U,n,k⟩:=(f.smooth.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
  have z:=effect_cont_zero B Y f (h:=fun _=>0) ⟨continuous_const,by simp⟩
  have L:∀ᶠ s:ℝ in 𝓝 0, (K:ℝ)*|s|^6≤1/40 :=
    (show Continuous (fun s:ℝ=>(K:ℝ)*|s|^6) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num))
  have w:=point_near A B Y (u:=u) (U:={v|ContDiffAt ℝ 2 F v})
    (f.smooth.eventually (by norm_num))
  have j:=z.norm.eventually (ge_mem_nhds (show ‖effect F u A B Y 0 0‖<1/4 by simp))
  filter_upwards [j,L.filter_mono nhdsWithin_le_nhds,
    (point_near A B Y n).filter_mono nhdsWithin_le_nhds,w.filter_mono nhdsWithin_le_nhds]
      with s i v p g
  refine ⟨?_,fun x y ex ey=>(effect_lip k (p x ex) (p y ey)).trans
    (mul_le_mul_of_nonneg_right v dist_nonneg),i⟩
  intro h b
  by_cases m : s=0
  · subst s;exact effect_cont_zero B Y f b
  have e : ContDiffAt ℝ 2 F (point u A B Y s (h s)) := g (h s) (b.2 s)
  exact ContinuousAt.continuousWithinAt <|
    ((continuousAt_id.pow 3).inv₀ (pow_ne_zero _ m)).smul
      ((e.continuousAt.comp (f:=fun r=>point u A B Y r (h r)) (point_cont u A B Y b.1).continuousAt).sub continuousAt_const)

variable {G H : ℝ→E→E}

omit [NormedSpace ℝ E] in
lemma combine (g:Local G (19/40) 0 s) (h:Local H (1/40) (1/4) s)
    (x y : E) (p : ‖x‖ ≤ 1) (q : ‖y‖ ≤ 1) :
    dist (G s x+H s x) (G s y+H s y) ≤ dist x y/2 :=
  (dist_add_add_le _ _ _ _).trans <| (add_le_add (g.lip _ _ p q) (h.lip _ _ p q)).trans
    (le_of_eq (by ring))

omit [NormedSpace ℝ E] in
theorem control (i:∀ᶠ s in 𝓝[≥] (0:ℝ), Local G (19/40) 0 s)
    (o:∀ᶠ s in 𝓝[≥] (0:ℝ), Local H (1/40) (1/4) s) :
    ∃ a, Control (fun s x=>G s x+H s x) a := by
  obtain ⟨r,p,g⟩:=mem_nhdsGE_iff_exists_Ico_subset.mp (i.and o)
  obtain ⟨a,q,e⟩:=exists_between p
  have m (s:ℝ) (z:s∈Icc 0 a) : Local G (19/40) 0 s ∧ Local H (1/40) (1/4) s :=
    g (show s∈Ico 0 r from ⟨z.1,z.2.trans_lt e⟩)
  refine ⟨a,q,fun h b s z=>(((m s z).1.cont _ b).add ((m s z).2.cont _ b)).mono
    Icc_subset_Ici_self,?_,fun s z=>combine (m s z).1 (m s z).2⟩
  intro s z x u
  obtain ⟨b,c⟩:=m s z
  have l:=combine b c x 0 u (by simp)
  rw [dist_zero_right] at l
  refine (norm_le_norm_sub_add _ (G s 0+H s 0)).trans ?_
  rw [←dist_eq_norm]
  exact (add_le_add l ((norm_add_le _ _).trans (add_le_add b.bound c.bound))).trans
    (by linarith only [u])

end ParabolicEscape
