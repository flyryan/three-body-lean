module

public import ParabolicEscape.Clock

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {h k : ℝ → E} {a d s t : ℝ}

def leftover (h : ℝ→E) (t : ℝ) := age t^3 • h (age t)

def impulse (G : ℝ → E → E) (h : ℝ → E) (t : ℝ) :=
  (-6:ℝ) • (age t^9 • mean 8 (fun s=>G s (h s)) (age t))

variable {G : ℝ→E→E}

lemma position (c : Control G a) (b : UnitPath h)
    (e : ∀ s∈Icc 0 a,h s=update G h s) (p : 0<t) (i : age t∈Ioo 0 a) :
    HasDerivAt (leftover h) (impulse G h t) t := by
  have m:=mean_diff 2 (mean_cont 8 (c.cont h b) c.pos.le) i
  have z:=((m.scomp t (age_deriv p)).const_smul (36:ℝ))
  have u:∀ᶠ r in 𝓝 t, age r∈Icc 0 a:=
    (age_deriv p).continuousAt (Icc_mem_nhds i.1 i.2)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (f:=fun r=>(36:ℝ) •
    (age r^3 • mean 2 (mean 8 (fun s=>G s (h s))) (age r))) ?_
  · unfold impulse
    simp only [smul_smul] at z ⊢
    convert z using 1
    · funext r; rw [Pi.smul_apply,Function.comp_apply,smul_smul]
    congr 1
    ring
  filter_upwards [u] with r k
  simp only [leftover,e _ k,update,smul_comm (age r^3) (36:ℝ)]

lemma acceleration (c : Control G a) (b : UnitPath h) (p : 0<t) (i : age t∈Ioo 0 a) :
    HasDerivAt (impulse G h) (age t^15 • G (age t) (h (age t))) t := by
  have z:=(((mean_diff 8 (c.cont h b) i).scomp t (age_deriv p)).const_smul (-6:ℝ))
  simp only [smul_smul] at z
  convert z using 1
  · rfl
  congr 1
  ring

omit [CompleteSpace E] in
lemma leftover_small (b : UnitPath h) : Tendsto (leftover h) atTop (𝓝 0) := by
  unfold leftover
  simpa only [Function.comp_def,zero_pow (by decide : 3≠0),zero_smul] using
    (age_limit.pow 3).smul ((b.1.tendsto 0).comp age_limit)

end ParabolicEscape
