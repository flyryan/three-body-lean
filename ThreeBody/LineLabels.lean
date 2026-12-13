module

public import ThreeBody.FirstLine

/-! # Changing labels including the instant of alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

lemma area_cycle (Q V : Bodies E) :
    area (Relabel.cycle Q,Relabel.cycle V) = area (Q,V) := by
  have hx : leftGap (Relabel.cycle Q) = rightGap Q := rfl
  have hy : rightGap (Relabel.cycle Q) = -(leftGap Q+rightGap Q) := by
    rw [gap_sum,neg_sub]
    rfl
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_right,
    real_inner_self_eq_norm_sq,real_inner_comm (rightGap Q) (leftGap Q)]
  ring

lemma area_flip (Q V : Bodies E) :
    area (Relabel.flip Q,Relabel.flip V) = area (Q,V) := by
  have hx : leftGap (Relabel.flip Q) = leftGap Q+rightGap Q := by rw [gap_sum];rfl
  have hy : rightGap (Relabel.flip Q) = -rightGap Q := by unfold rightGap Relabel.flip;simp
  unfold area
  dsimp only
  rw [hx,hy,norm_neg,norm_add_sq_real,inner_neg_right,inner_add_left,real_inner_self_eq_norm_sq]
  ring

omit [InnerProductSpace ℝ E] in
lemma ordinary_cycle (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.cycle Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  unfold leftGap rightGap Relabel.cycle
  dsimp only
  rw [norm_sub_rev Q.1 Q.2.2,norm_sub_rev Q.1 Q.2.1]
  exact ⟨hb,hc,ha⟩

omit [InnerProductSpace ℝ E] in
lemma ordinary_flip (h : Sundman.ordinary Q) : Sundman.ordinary (Relabel.flip Q) := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths h
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  unfold leftGap rightGap Relabel.flip
  dsimp only
  rw [norm_sub_rev Q.2.1 Q.2.2]
  exact ⟨hc,hb,ha⟩

theorem FirstLine.cycle (H : FirstLine M T q v) :
    FirstLine (Relabel.next M) T (fun t => Relabel.cycle (q t))
      (fun t => Relabel.cycle (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_cycle (H.ordinary t h),?_,?_,
    fun t h => Relabel.cycle_rank (H.rank t h),(area_cycle _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)
  intro t ht
  rw [← Relabel.cycle_accel]
  have h := H.newton t ht
  exact h.snd.fst.prodMk (h.snd.snd.prodMk h.fst)

theorem FirstLine.reverse (H : FirstLine M T q v) :
    FirstLine (Relabel.reverse M) T (fun t => Relabel.flip (q t))
      (fun t => Relabel.flip (v t)) := by
  refine ⟨H.time,by rw [H.rest];rfl,fun t h => ordinary_flip (H.ordinary t h),?_,?_,
    fun t h => Relabel.flip_rank (H.rank t h),(area_flip _ _).trans H.finish⟩
  · intro t ht
    have h := H.speed t ht
    exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)
  intro t ht
  rw [← Relabel.flip_accel]
  have h := H.newton t ht
  exact h.fst.prodMk (h.snd.snd.prodMk h.snd.fst)

omit [InnerProductSpace ℝ E] in
lemma flip_sides (Q : Bodies E) : d12 (Relabel.flip Q) = d13 Q ∧ d23 (Relabel.flip Q) = d23 Q ∧
    d13 (Relabel.flip Q) = d12 Q := by
  exact ⟨rfl,by unfold d23 Relabel.flip;dsimp only;rw [norm_sub_rev],rfl⟩

end ThreeBody.Release
