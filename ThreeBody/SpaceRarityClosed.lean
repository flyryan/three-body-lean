module

public import ThreeBody.SpaceRarityInterpolate

/-! # Closed positive fibers and limits under changes to the mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

def priceVector (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (pace p.1 p.2.1 p.2.2,loadSq p.1 p.2.1 p.2.2)

set_option maxHeartbeats 900000 in
lemma Strip.price_cont (h : Strip k t) (r : ℝ) :
    ContinuousAt priceVector (k,r,t) := by
  have hd : Locator.det (k,r,t).1 (k,r,t).2.2≠0 := h.determinant.ne'
  have ha : ContinuousAt (fun x : ℝ × ℝ × ℝ => meanSq x.1 x.2.1 x.2.2) (k,r,t) := by
    unfold meanSq large Locator.det
    unfold Locator.det at hd
    fun_prop (disch:=assumption)
  have hn : ContinuousAt (fun x : ℝ × ℝ × ℝ => quotient x.1 x.2.1 x.2.2) (k,r,t) := by
    unfold quotient small Locator.det
    unfold Locator.det at hd
    fun_prop (disch:=assumption)
  unfold priceVector pace loadSq Narrow.P3
  fun_prop

lemma limited (hk : 1<k) (h : feasible k r) : r<1 := by
  obtain ⟨t,j⟩ := h
  linarith only [pressure_bound (zero_lt_one.trans hk) j,j.time]

set_option maxHeartbeats 600000 in
theorem room_limit {K R T : ℕ → ℝ} (hk : 1<k) (hr : 0<r)
    (ck : Tendsto K atTop (𝓝 k)) (cr : Tendsto R atTop (𝓝 r)) (ct : Tendsto T atTop (𝓝 t))
    (hv : ∀ i, 1<K i) (hw : ∀ i, 0<R i) (hg : ∀ i, Room (K i) (R i) (T i)) :
    Room k r t := by
  have hj (i : ℕ) := strip_of_room (hv i) (hw i) (hg i)
  have he : Tendsto (fun i => test (K i) (R i) (T i)) atTop (𝓝 (test k r t)) := by
    have hc : Continuous (fun p : ℝ × ℝ × ℝ => test p.1 p.2.1 p.2.2) := by
      unfold test large small Locator.det
      fun_prop
    have htst := (hc.continuousAt (x:=(k,r,t))).tendsto.comp (ck.prodMk_nhds (cr.prodMk_nhds ct))
    exact htst
  have he₀ : test k r t=0 :=
    tendsto_nhds_unique he (tendsto_const_nhds.congr (fun i => ((hj i).root_test (hg i)).symm))
  have ht₀ : 0≤t := ge_of_tendsto' ct fun i => (hj i).pos.le
  have ht := ht₀.lt_of_ne (fun hj => (zero_test k hr).ne (hj.symm ▸ he₀))
  have j : Strip k t := ⟨hk,ht,le_of_tendsto' ct (fun i => (hj i).top),
    le_of_tendsto' (ck.mul ct) (fun i => (hj i).tilt)⟩
  have hr₁ := le_of_tendsto' cr (fun i => (limited (hv i) ⟨_,hg i⟩).le)
  obtain ⟨g,hp⟩ := j.evaluation hr hr₁ he₀
  have hy := (j.price_cont r).tendsto.comp (ck.prodMk_nhds (cr.prodMk_nhds ct))
  have hy₁ : Tendsto (fun i => pace (K i) (R i) (T i)) atTop (𝓝 (pace k r t)) := continuous_fst.continuousAt.tendsto.comp hy
  have hy₂ : Tendsto (fun i => loadSq (K i) (R i) (T i)) atTop (𝓝 (loadSq k r t)) := continuous_snd.continuousAt.tendsto.comp hy
  have h₁ : 0≤pace k r t := ge_of_tendsto' hy₁ (fun i => (hg i).motion)
  have h₂ : loadSq k r t≤pace k r t ^ 2 :=
    le_of_tendsto_of_tendsto' hy₂ (hy₁.pow 2) (fun i => (hg i).capacity)
  refine ⟨ht,j.early,g.mean,g.spread,?_,?_,h₁,h₂⟩
  · rw [square]
    exact j.thin g.spread g.offset
  have hm := g.mass
  rw [scale,hp] at hm
  exact hm

theorem feasible_limit {K R : ℕ → ℝ} (hk : 1<k) (hr : 0<r)
    (ck : Tendsto K atTop (𝓝 k)) (cr : Tendsto R atTop (𝓝 r))
    (hv : ∀ i, 1<K i) (hw : ∀ i, 0<R i) (hg : ∀ i, feasible (K i) (R i)) : feasible k r := by
  unfold feasible at hg
  choose T HT using hg
  have hb (i : ℕ) : T i ∈ Icc 0 (1/30:ℝ) :=
    ⟨(HT i).time.le,(strip_of_room (hv i) (hw i) (HT i)).top⟩
  obtain ⟨t,_,φ,hφ,ct⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨t,room_limit hk hr (ck.comp hφ.tendsto_atTop) (cr.comp hφ.tendsto_atTop) ct
    (fun i => hv (φ i)) (fun i => hw (φ i)) (fun i => HT (φ i))⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
