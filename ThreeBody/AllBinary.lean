module

public import ThreeBody.BinaryRay

/-! # At every fixed negative energy, every labeled binary first lineup has exactly one release shape and size -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

open Relabel

omit [InnerProductSpace ℝ E] in
lemma cycle_distances (Q : Bodies E) :
    distances (cycle Q) = cycle (distances Q) := by
  simp only [cycle,distances,leftGap,rightGap,norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1]

omit [InnerProductSpace ℝ E] in
lemma cycle_binding (M : Masses) (Q : Bodies E) :
    (Relabel.next M).binding (cycle Q) = M.binding Q := by
  simp only [cycle,Relabel.next,Masses.binding,norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1]
  ring

theorem cycle_contact (H : FirstContact M T q v) :
    FirstContact (Relabel.next M) T (fun s => cycle (q s)) (fun s => cycle (v s)) := by
  refine ⟨⟨H.time,by rw [H.rest];rfl,H.continuous.snd.fst.prodMk
    (H.continuous.snd.snd.prodMk H.continuous.fst),fun t ht => cycle_rank (H.rank t ht),?_,?_⟩,?_⟩
  · intro t ht
    have hh := H.speed t ht
    exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)
  · intro t ht
    rw [← cycle_accel]
    have hh := H.newton t ht
    exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)
  exact (line_iff _).mpr (fun h => (line_iff _).mp H.line (cycle_rank (cycle_rank h)))

variable [ProperSpace E] {s : Triple}

theorem Reachable.cycle (H : Reachable E M h s) :
    Reachable E (Relabel.next M) h (Relabel.cycle s) := by
  obtain ⟨X,hX⟩ := H
  obtain ⟨T,q,v,G,he,_,hd⟩ := firstMap_spec X
  have hq := G.rank 0 (left_mem_Ico.mpr G.time)
  have hb := (cycle_binding M _).trans he
  let Y : Domain E (Relabel.next M) h :=
    ⟨distances (Relabel.cycle (q 0)),_,cycle_rank hq,hb,rfl⟩
  refine ⟨Y,(firstMap_iff Y _).mpr
    ⟨_,_,_,cycle_contact G,hb,rfl,(cycle_distances _).trans ?_⟩⟩
  rw [hd,hX]

theorem Reachable.unique (H : Reachable E M h s) :
    ∃! X : Domain E M h, firstMap X = s := by
  obtain ⟨X,hX⟩ := H
  exact ⟨X,hX,fun Y hY => firstMap_injective M _ (hY.trans hX.symm)⟩

/-- The three possible colliding pairs. The third body's distance is
arbitrary and strictly positive. No equal-mass or symmetry assumption. -/
theorem all_binary (A : Axes E) (M : Masses) (hh : 0 < h) (hr : 0 < r) :
    (∃! X : Domain E M h, firstMap X = (0,r,r)) ∧
    (∃! X : Domain E M h, firstMap X = (r,0,r)) ∧
    (∃! X : Domain E M h, firstMap X = (r,r,0)) :=
  ⟨(pair23 A (Relabel.next (Relabel.next M)) hh hr).cycle.unique,
    (pair23 A M hh hr).unique,
    (pair23 A (Relabel.next M) hh hr).cycle.cycle.unique⟩

end ThreeBody.Release.Binary
