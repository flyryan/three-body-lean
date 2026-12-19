module

public import Outbound.Scaled

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}
open scoped NNReal
variable {U : Set E} {K : ℝ≥0}

structure Small (u b c : E) (U : Set E) (K : ℝ≥0) (a : ℝ) : Prop where
  pos : 0<a
  unit : a≤1
  start : u∈U
  near : ∀ h : ℝ → E,UnitPath h → MapsTo (scaled u b c h) (Icc 0 a) U
  stay : ∀ s∈Icc 0 a,2*(K:ℝ)*control b c s ≤ 1
  shrink : ∀ s∈Icc 0 a, 4*(K:ℝ)*s ≤ 1/2

lemma small_exists (n : U∈𝓝 u) (b c : E) (K : ℝ≥0) : ∃ a,Small u b c U K a := by
  obtain ⟨r,rp,m⟩ := Metric.mem_nhds_iff.mp n
  have e := (control_cont b c).continuousAt (x:=0)
  have h : ∀ᶠ t : ℝ in 𝓝 0, t * control b c t < r ∧
      2*(K:ℝ)*control b c t ≤ 1 ∧ 4*(K:ℝ)*t ≤ 1/2 ∧ t≤1 := by
    refine ((continuousAt_id.mul e).eventually (gt_mem_nhds (by simpa using rp))).and ?_
    refine ((continuousAt_const.mul e).eventually (ge_mem_nhds (by simp))).and ?_
    refine ((continuousAt_const.mul continuousAt_id).eventually
      (ge_mem_nhds (by norm_num))).and ?_
    exact ge_mem_nhds (by norm_num)
  obtain ⟨l,r',⟨p,q⟩,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a,g,d⟩ := exists_between q
  have w (s : ℝ) (hs : s∈Icc 0 a) :=
    k (show s∈Ioo l r' from ⟨p.trans_le hs.1,hs.2.trans_lt d⟩)
  refine ⟨a,g,(w a (right_mem_Icc.mpr g.le)).2.2.2,mem_of_mem_nhds n,?_,
    fun s hs=>(w s hs).2.1,fun s hs=>(w s hs).2.2.1⟩
  intro f hf s hs
  exact m (mem_ball.mpr ((scaled_bound _ _ _ hf hs.1).trans_lt (w s hs).1))

end Outbound
