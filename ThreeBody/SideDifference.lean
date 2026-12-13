module

public import ThreeBody.NewtonDrop

/-! # The difference between two squared side lengths and its acceleration -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Uniform ThreeBody.Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T t : ℝ} {q v : ℝ → Bodies E}

def gap (Q : Bodies E) := d12 Q - d13 Q
def rate (Q V : Bodies E) := 2*(r12 Q V-r13 Q V)
def curvature (M : Masses) (Q V : Bodies E) := 2*gap V+rate Q (M.accel Q)

lemma rate_rest (Q : Bodies E) : rate Q 0 = 0 := by simp [rate,r12,r13,leftGap]
lemma curvature_rest (M : Masses) (Q : Bodies E) : curvature M Q 0 = rate Q (M.accel Q) := by
  simp [curvature,gap,d12,d13]

omit [InnerProductSpace ℝ E] in
lemma gap_cont : Continuous (gap (E := E)) := by unfold gap d12 d13; fun_prop

lemma curvature_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => curvature M z.1 z.2) (Q,V) := by
  have ha : ContinuousAt (fun z : State E => M.accel z.1) (Q,V) :=
    (field_smooth M hq (V := V)).continuousAt.snd
  unfold curvature gap d12 d13 rate r12 r13 leftGap
  fun_prop

lemma arms_deriv (h : HasDerivAt q V t) :
    HasDerivAt (fun s => (q s).2.1-(q s).1) (V.2.1-V.1) t ∧
    HasDerivAt (fun s => (q s).2.2-(q s).1) (V.2.2-V.1) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) V.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) V.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) V.2.2 t := h.snd.snd
  exact ⟨h₂.sub h₁,h₃.sub h₁⟩

lemma Drop.gap_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => gap (q s)) (rate (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  convert! d.1.norm_sq.sub d.2.norm_sq using 1
  simp only [rate,r12,r13,leftGap]
  ring

lemma Drop.rate_deriv (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => rate (q s) (v s)) (curvature M (q t) (v t)) t := by
  have d := arms_deriv (H.speed t ht)
  have a := arms_deriv (H.newton t ht)
  convert! (((d.1.inner ℝ a.1).sub
    (d.2.inner ℝ a.2)).const_mul 2) using 1
  simp only [curvature,rate,gap,r12,r13,leftGap,d12,d13,real_inner_self_eq_norm_sq]
  ring

/-- At equal arms only the difference of the base masses survives.
All quantities are in physical time. -/
theorem equal_arms (M : Masses) (he : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.1‖) :
    curvature M Q 0 = M.G*(M.m₃-M.m₂)*d23 Q*
      ((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.2.1‖^3)⁻¹) := by
  rw [curvature_rest,rate,r12,r13]
  have hb : Q.2.2-Q.2.1 = (Q.2.2-Q.1)-(Q.2.1-Q.1) := by abel
  unfold leftGap Masses.accel pull d23
  rw [hb]
  generalize Q.2.1-Q.1 = u, Q.2.2-Q.1 = w at he ⊢
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_neg_right,
    real_inner_self_eq_norm_sq,real_inner_comm w u,norm_sub_sq_real,he]
  ring

end ThreeBody.Release
