module

public import ThreeBody.ReleaseWindow

/-! # A first regular lineup from three signs at an intermediate time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

variable {z : ℝ → State E}

theorem Drop.arrives [ProperSpace E] (H : Drop M r q v) (hg : Guard M (q 0))
    (hc : Strong M (q r) (v r)) : ∃ T z, Reaches (field M) area regular r (phase q v) T z := by
  have hp := clearance_pos M hc.2.2.ne
  exact regular_exit H.time.le area_cont (fun _ h => Sundman.ordinary_triangle M h)
    H.own (safe_compact _ _) (fun _ _ G => H.window hg hc G)
    (fun _ hz => field_regular M (safe_regular hp hz))
    (fun _ hz => regular_near (safe_regular hp hz))

lemma Drop.restrict_to (H : Drop M r q v)
    (G : Reaches (field M) area regular r (phase q v) T z) (ht : t ∈ Ico r T) :
    Drop M t (fun s => (z s).1) (fun s => (z s).2) := by
  exact H.extend ⟨ht.1,G.agrees,fun u hu => G.positive u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => G.motion u ⟨hu.1,hu.2.trans ht.2.le⟩⟩

theorem Drop.before_line (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Reaches (field M) area regular r (phase q v) T z) (ht : t ∈ Ico r T) :
    d23 (z t).1 < d12 (z t).1 ∧ d12 (z t).1 < d13 (z t).1 := by
  have hh := H.restrict_to G ht
  have h₀ : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  have h₁ : z r = (q r,v r) := G.agrees (right_mem_Icc.mpr H.time.le)
  exact (hh.separation (by rw [h₀];exact hg) (r := r) ⟨H.time.le,ht.1⟩
    (by rw [h₁];exact hc.committed) (right_mem_Icc.mpr ht.1)).2

theorem Drop.at_line (H : Drop M r q v) (hg : Guard M (q 0)) (hc : Strong M (q r) (v r))
    (G : Reaches (field M) area regular r (phase q v) T z) :
    d23 (z T).1 ≤ d12 (z T).1 ∧ d12 (z T).1 ≤ d13 (z T).1 := by
  have hh : ContinuousAt (fun s => (z s).1) T :=
    (G.motion T (right_mem_Icc.mpr (H.time.trans G.length).le)).continuousAt.fst
  have ha := (hh.snd.fst.sub hh.fst).norm.pow 2
  have hb := (hh.snd.snd.sub hh.snd.fst).norm.pow 2
  have hd := (hh.snd.snd.sub hh.fst).norm.pow 2
  have hm : ∀ᶠ t in 𝓝[<] T, d23 (z t).1 < d12 (z t).1 ∧ d12 (z t).1 < d13 (z t).1 :=
    by filter_upwards [Ico_mem_nhdsLT G.length] with u hu using H.before_line hg hc G hu
  exact ⟨le_of_tendsto_of_tendsto (hb.continuousWithinAt (s := Iio T))
    ha.continuousWithinAt (hm.mono fun _ h => h.1.le),
    le_of_tendsto_of_tendsto (ha.continuousWithinAt (s := Iio T))
    hd.continuousWithinAt (hm.mono fun _ h => h.2.le)⟩

end ThreeBody.Release
