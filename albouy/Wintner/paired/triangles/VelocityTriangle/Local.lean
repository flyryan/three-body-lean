module

public import VelocityTriangle.Bias

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

lemma inside (C L:Chart) (p:0<K) (d:9*‖D‖=2*K^3) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), Local (fun t=>close (base K C L t) D t) (19/40) 0 s := by
  filter_upwards [(eventually_safe C L p).filter_mono nhdsWithin_le_nhds] with s r
  refine ⟨?_,fun _ _ =>near_bound p r d,by simp [close,gain]⟩
  intro h b
  have g:= (r.close p (b.2 s)).2.2
  have z:=r.pos p
  have k:= b.1
  apply ContinuousAt.continuousWithinAt
  unfold close gain
  fun_prop (disch:=positivity)

def remnant (K:ℝ) (D:Chart) (F:Chart→Chart) (U A B C L W:Chart) (s:ℝ) (x:Chart) :=
  bias K C L s • D + residual F U A B C L (F U) W s x

lemma outside (B C L D:Chart) (p:0<K) (e:Expansion F U A W) :
    ∀ᶠ s in 𝓝[≥] (0:ℝ), Local (remnant K D F U A B C L W) (1/40) (1/4) s := by
  have g:ContinuousAt (fun t=>bias K C L t • D) 0 :=
    (bias_cont p (by simpa using p)).smul continuousAt_const
  have j:=g.norm.eventually (ge_mem_nhds (by simp : ‖bias K C L 0 • D‖<1/8))
  filter_upwards [regular_local B C L (F U) e,j.filter_mono nhdsWithin_le_nhds,
    (eventually_safe C L p).filter_mono nhdsWithin_le_nhds] with s v w r
  refine ⟨fun h b=> ((bias_cont p (r.pos p)).smul continuousAt_const).continuousWithinAt.add
    (v.cont h b),?_,?_⟩
  · intro x y i k
    rw [remnant,remnant,dist_add_left]
    exact v.lip _ _ i k
  · exact (norm_add_le _ _).trans ((add_le_add w v.bound).trans (by norm_num))

def driving (K:ℝ) (D:Chart) (F:Chart→Chart) (U A B C L W:Chart) (s:ℝ) (x:Chart) :=
  close (base K C L s) D s x + remnant K D F U A B C L W s x

theorem fixed (B C L:Chart) (p:0<K) (d:9*‖D‖=2*K^3) (e:Expansion F U A W) :
    ∃ a h, Control (driving K D F U A B C L W) a ∧ UnitPath h ∧
      ∀ s∈Icc 0 a, h s = update (driving K D F U A B C L W) h s := by
  obtain ⟨a,c⟩:=control (inside C L p d) (outside B C L D p e)
  exact ⟨a,_,c,(exists_fixed c).choose_spec⟩

end VelocityTriangle
