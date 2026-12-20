module

public import ParabolicEscape.Pair

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}

lemma internal (p:0<K) (d:9*‖D‖=2*K^3) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), Local (close K D) (19/40) 0 s := by
  have e:∀ᶠ s:ℝ in 𝓝 0, |s|^7≤K/100 :=
    (show Continuous (fun s:ℝ=>|s|^7) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by simpa using (show 0<K/100 by positivity)))
  filter_upwards [e.filter_mono nhdsWithin_le_nhds] with s l
  refine ⟨?_,fun _ _ =>secant_bound p l d,by simp [close,gain]⟩
  intro h b
  have g:= (safe p l (b.2 s)).2.2
  have k:= b.1
  apply ContinuousAt.continuousWithinAt
  unfold close gain
  fun_prop (disch:=positivity)

def combined (K:ℝ) (D:Chart) (F:Chart→Chart) (U A B:Chart) (s:ℝ) (x:Chart) :=
  close K D s x + effect F U A B (F U) s x

theorem solve (B:Chart) (p:0<K) (d:9*‖D‖=2*K^3) (f:Flat F U A) :
    ∃ a h, Control (combined K D F U A B) a ∧ UnitPath h ∧
      ∀ s∈Icc 0 a, h s = update (combined K D F U A B) h s := by
  obtain ⟨a,c⟩:=control (internal p d) (external B (F U) f)
  exact ⟨a,_,c,(exists_fixed c).choose_spec⟩

end ParabolicEscape
