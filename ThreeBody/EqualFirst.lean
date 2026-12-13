module

public import ThreeBody.Nudge
public import ThreeBody.LastComparison

/-! # Every scalene equal-mass drop reaches a regular first lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def Arrives (M : Masses) (X : Bodies E) := ∃ T q v, q 0 = X ∧ FirstLine M T q v

lemma Lands.arrives (h : Lands M Q) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H,_⟩ := h
  exact ⟨T,q,v,hq,H⟩

lemma of_cycle (h : Arrives (Relabel.next M) (Relabel.cycle Q)) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.cycle.cycle⟩

lemma of_flip (h : Arrives (Relabel.reverse M) (Relabel.flip Q)) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.reverse⟩

theorem equal_sorted [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (ha : d12 Q < d13 Q) : Lands M Q := by
  have hw := hm.1.trans hm.2
  apply guarded_release hq _ (sub_neg.mpr ha)
  refine ⟨hw.le,hm.2.le,?_⟩
  rw [hw,sub_self,zero_mul]
  exact mul_pos (add_pos M.h₃ M.h₃) (sub_pos.mpr hb)

theorem equal_shortest [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (hc : d23 Q < d13 Q)
    (h : d12 Q ≠ d13 Q) : Arrives M Q := by
  rcases h.lt_or_gt with ha|ha
  · exact (equal_sorted hm hq hb ha).arrives
  apply of_flip
  have hh : d23 (Relabel.flip Q) < d12 (Relabel.flip Q) := by
    rw [(flip_sides Q).1,(flip_sides Q).2.1]
    exact hc
  exact (equal_sorted (M := Relabel.reverse M) ⟨hm.1.trans hm.2,hm.2.symm⟩
    (Relabel.flip_rank hq) hh ha).arrives

theorem equal_arrives [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) : Arrives M Q := by
  have h₁ : (Relabel.next M).m₁ = (Relabel.next M).m₂ ∧
      (Relabel.next M).m₂ = (Relabel.next M).m₃ := ⟨hm.2,(hm.1.trans hm.2).symm⟩
  have h₂ : (Relabel.next (Relabel.next M)).m₁ = (Relabel.next (Relabel.next M)).m₂ ∧
      (Relabel.next (Relabel.next M)).m₂ = (Relabel.next (Relabel.next M)).m₃ :=
    ⟨(hm.1.trans hm.2).symm,hm.1⟩
  obtain ⟨ha,hb,hc⟩ := cycle_sides Q
  obtain ⟨ha',hb',hc'⟩ := cycle_sides (Relabel.cycle Q)
  rcases h.1.lt_or_gt with h₀|h₀
  · rcases h.2.1.lt_or_gt with h₁₂|h₁₂
    · apply of_cycle
      apply of_cycle
      apply equal_shortest h₂ (Relabel.cycle_rank (Relabel.cycle_rank hq)) _ _
        (cycle_scalene (cycle_scalene h)).1
      · rwa [hb',hc,ha',hb]
      · rwa [hb',hc,hc',ha]
    exact equal_shortest hm hq h₁₂ (h₁₂.trans h₀) h.1
  rcases h.2.2.lt_or_gt with h₁₃|h₁₃
  · apply of_cycle
    apply equal_shortest h₁ (Relabel.cycle_rank hq) _ _ (cycle_scalene h).1
    · rwa [hb,ha]
    · rwa [hb,hc]
  exact equal_shortest hm hq (h₁₃.trans h₀) h₁₃ h.1

/-- The entire segment, including the first alignment, has the initial strict ordering. -/
theorem equal_through [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) :
    ∃ T q v, q 0 = Q ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder Q (q t) := by
  obtain ⟨T,q,v,h₀,H⟩ := equal_arrives hm hq h
  subst Q
  exact ⟨T,q,v,rfl,H,fun _ ht => H.order_through hm h ht⟩

end ThreeBody.Release
