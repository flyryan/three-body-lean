module

public import ThreeBody.PairCriterion

/-! # Relabeling a physical Newtonian motion -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody.Relabel
variable {E : Type*}

def cycle (Q : Bodies E) : Bodies E := (Q.2.1,Q.2.2,Q.1)
def flip (Q : Bodies E) : Bodies E := (Q.1,Q.2.2,Q.2.1)
def next (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩
def reverse (M : Masses) : Masses :=
  ⟨M.m₁,M.m₃,M.m₂,M.G,M.h₁,M.h₃,M.h₂,M.grav⟩

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {M : Masses} {T : ℝ} {q v : ℝ → Bodies E} {b : E}

lemma cycle_rank (h : triangle Q) : triangle (cycle Q) := by
  have h₁ : leftGap (cycle Q) = rightGap Q := rfl
  have h₂ : rightGap (cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  rw [real_inner_comm (rightGap Q) (leftGap Q)] at h
  linarith only [h]

lemma flip_rank (h : triangle Q) : triangle (flip Q) := by
  have h₁ : leftGap (flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have h₂ : rightGap (flip Q) = -rightGap Q := by unfold rightGap flip; simp
  unfold triangle Variational.independent at *
  rw [h₁,h₂,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,
    real_inner_self_eq_norm_sq]
  linarith only [h]

lemma pull_swap (x y : E) : pull (x-y) = -pull (y-x) := by
  rw [← neg_sub y x,pull,norm_neg,smul_neg,pull]

theorem cycle_accel (M : Masses) (Q : Bodies E) :
    cycle (M.accel Q) = (next M).accel (cycle Q) := by
  simp only [cycle,next,Masses.accel,pull_swap Q.1 Q.2.2,pull_swap Q.1 Q.2.1]
  ext <;> module

theorem flip_accel (M : Masses) (Q : Bodies E) :
    flip (M.accel Q) = (reverse M).accel (flip Q) := by
  simp only [flip,reverse,Masses.accel,pull_swap Q.2.1 Q.2.2]
  ext <;> module

theorem cycle_fall (H : Fall M T q v) :
    Fall (next M) T (fun t => cycle (q t)) (fun t => cycle (v t)) := by
  refine ⟨H.time,H.positions.snd.fst.prodMk (H.positions.snd.snd.prodMk H.positions.fst),
    H.velocities.snd_nhds.fst_nhds.prodMk_nhds (H.velocities.snd_nhds.snd_nhds.prodMk_nhds H.velocities.fst_nhds),
    fun t ht => cycle_rank (H.rank t ht),⟨H.finish.2,(H.finish.1.trans H.finish.2).symm⟩,?_,?_⟩
  · intro t ht
    have hh := H.speed t ht
    exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)
  intro t ht
  rw [← cycle_accel]
  have hh := H.newton t ht
  exact hh.snd.fst.prodMk (hh.snd.snd.prodMk hh.fst)

theorem flip_fall (H : Fall M T q v) :
    Fall (reverse M) T (fun t => flip (q t)) (fun t => flip (v t)) := by
  refine ⟨H.time,H.positions.fst.prodMk (H.positions.snd.snd.prodMk H.positions.snd.fst),
    H.velocities.fst_nhds.prodMk_nhds (H.velocities.snd_nhds.snd_nhds.prodMk_nhds H.velocities.snd_nhds.fst_nhds),
    fun t ht => flip_rank (H.rank t ht),⟨H.finish.1.trans H.finish.2,H.finish.2.symm⟩,?_,?_⟩
  · intro t ht
    have hh := H.speed t ht
    exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)
  intro t ht
  rw [← flip_accel]
  have hh := H.newton t ht
  exact hh.fst.prodMk (hh.snd.snd.prodMk hh.snd.fst)

theorem cycle_direct (H : Collapse M Q b T V) :
    Collapse (next M) (cycle Q) ((next M).center (cycle V)) T (cycle V) := by
  obtain ⟨_,q,v,G,rfl,rfl⟩ := H
  exact ⟨rfl,_,_,cycle_fall G,rfl,rfl⟩

theorem flip_direct (H : Collapse M Q b T V) :
    Collapse (reverse M) (flip Q) ((reverse M).center (flip V)) T (flip V) := by
  obtain ⟨_,q,v,G,rfl,rfl⟩ := H
  exact ⟨rfl,_,_,flip_fall G,rfl,rfl⟩

end ThreeBody.Relabel
