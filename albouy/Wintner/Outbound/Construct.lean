module

public import Outbound.Reaction

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}
open scoped NNReal
variable {U : Set E} {K : ℝ≥0}

structure Solution (F : E → E) (u b : E) (h : ℝ → E) (a : ℝ) : Prop where
  pos : 0<a
  path : UnitPath h
  zero : h 0=0
  derivative : ∀ t∈Ioo 0 a, HasDerivAt h (react F u b h t) t

theorem construct [CompleteSpace E] (b : E) (n : U∈𝓝 u) (l : LipschitzOnWith K F U) :
    ∃ a h, Solution F u b h a := by
  obtain ⟨a,w⟩ := small_exists n b (F u) K
  let T (h : ℝ → E) := integ (react F u b h)
  have d (h) (y : UnitPath h) : ContinuousOn (T h) (Icc 0 a) ∧ ∀ t∈Icc 0 a, ‖T h t‖≤1 := by
    refine ⟨cont_integ w.pos.le (w.continuous l y),?_⟩
    intro t p
    have e (x) (r : x∈Icc 0 t) := Icc_subset_Icc_right p.2 r
    have k := integ_bound (h:=react F u b h) p.1
      (fun x hx => (w.bound l y (e x hx)).trans (w.stay x (e x hx)))
    rw [one_mul] at k
    exact k.trans (p.2.trans w.unit)
  have J (h k) (f : UnitPath h) (g : UnitPath k) (d) (p : 0≤d)
      (r : ∀ t, dist (h t) (k t)≤d) (t) (z : t∈Icc 0 a) :
      dist (T h t) (T k t)≤1/2*d := by
    apply (gap_integ z (w.continuous l f) (w.continuous l g)
      (fun x hx => w.lip l f g p r (Icc_subset_Icc_right z.2 hx))).trans
    exact mul_le_of_le_one_right (by positivity) (z.2.trans w.unit)
  obtain ⟨h,y,t⟩ := confined w.pos T d J
  refine ⟨a,h,w.pos,y,(t 0 ⟨le_rfl,w.pos.le⟩).trans (integ_zero _),?_⟩
  intro s z
  refine (diff_integ (w.continuous l y) z).congr_of_eventuallyEq ?_
  exact (eventually_mem_set.mpr (Icc_mem_nhds z.1 z.2)).mono t

end Outbound
