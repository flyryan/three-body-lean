module

public import ThreeBody.SampleInjective

/-! # Continuous reconstruction of time and release lengths for every noncollinear observation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

open Binary
variable [ProperSpace E]

lemma all_levels (hh : 0 < h) (x : Domain E M h × unitInterval) :
    P.atLevel hh (P.size x) x.1 = P.sample x := by
  obtain ⟨X,u⟩ := x
  have hn := (P.size_strict X).antitone
  have hz : P.selected hh (P.size (X,u)) X = u := by
    apply (P.size_strict X).injective
    change P.size (X,P.selected hh (P.size (X,u)) X) = P.size (X,u)
    rw [P.selected_size,clip,min_eq_left (hn (show (0:unitInterval) ≤ u from u.property.1)),
      max_eq_right (hn (show u ≤ (1:unitInterval) from u.property.2))]
  simp only [atLevel,hz]

theorem sample_inverse (hh : 0 < h) {ι : Type*} {L : Filter ι}
    {x : Domain E M h × unitInterval} {f : ι → Domain E M h × unitInterval}
    (hg : genuine E (P.sample x)) (ht : Tendsto (P.sample ∘ f) L (𝓝 (P.sample x))) :
    Tendsto f L (𝓝 x) := by
  let a := areaSq (P.sample x)/2
  let b := ‖P.sample x‖+1
  have ha : 0 < a := half_pos hg.area
  let K := pool E M h a (diameterCap M h b) ×ˢ (univ : Set unitInterval)
  have hk : IsCompact K := (pool_compact M h ha _).prod isCompact_univ
  have hb : ∀ᶠ i in L, f i ∈ K := by
    filter_upwards [((Binary.area_cont.tendsto _).comp ht).eventually
      (lt_mem_nhds (half_lt_self hg.area)),ht.norm.eventually (gt_mem_nhds (lt_add_one _))]
      with i hi hj
    refine ⟨P.bounded_source hh (I := P.size (f i)) ?_ ?_,mem_univ _⟩
    · rw [P.all_levels]
      exact hi.le
    rw [P.all_levels]
    exact hj.le
  apply _root_.tendsto_nhds.mpr
  intro V ho hv
  change ∀ᶠ i in L, f i ∈ V
  have hc := ((hk.diff ho).image (P.sample_cont hh)).isClosed
  have hu : P.sample x ∈ (P.sample '' (K \ V))ᶜ := by
    rintro ⟨y,hy,he⟩
    exact hy.2 ((P.sample_injective hh he).symm ▸ hv)
  filter_upwards [hb,ht.eventually (hc.isOpen_compl.mem_nhds hu)] with i hi hj
  by_contra hn
  exact hj ⟨f i,⟨hi,hn⟩,rfl⟩

theorem time_limit (hh : 0 < h) {ι : Type*} {L : Filter ι}
    {x : Domain E M h × unitInterval} {f : ι → Domain E M h × unitInterval}
    (hg : genuine E (P.sample x)) (ht : Tendsto (P.sample ∘ f) L (𝓝 (P.sample x))) :
    Tendsto (P.clock ∘ f) L (𝓝 (P.clock x)) :=
  (P.clock_cont.tendsto _).comp (P.sample_inverse hh hg ht)

end Family

end Slice

end ThreeBody.Release
