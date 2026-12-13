module

public import ThreeBody.FirstLine

/-! # Strict signs survive perturbations of the state -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def Strict (M : Masses) (Q V : Bodies E) :=
  gap Q < 0 ∧ 0 < imbalance M Q V ∧ impulse M Q V < 0

lemma Strict.strong (h : Strict M Q V) : Strong M Q V := ⟨h.1,h.2.1.le,h.2.2⟩

lemma signs_cont (M : Masses) (hq : triangle Q) (V : Bodies E) :
    ContinuousAt (fun z : State E => imbalance M z.1 z.2) (Q,V) ∧
    ContinuousAt (fun z : State E => impulse M z.1 z.2) (Q,V) := by
  have hx : Continuous (x (E := E)) := by unfold x rightGap; fun_prop
  have hy : Continuous (y (E := E) M) := by unfold y; fun_prop
  have ha : Continuous (fun z : State E => area2 (x z.1) (y M z.1)) := by
    unfold area2; fun_prop
  have ht : Continuous (fun z : State E => turn (x z.1) (y M z.1) (x z.2)) := by
    unfold turn; fun_prop
  have hp := positive M hq
  constructor
  · have hc : ContinuousAt (fun z : State E => C M z.1 z.2) (Q,V) := by
      unfold C coeff
      simp only [swap_area (x _) (y M _)]
      exact ContinuousAt.div (by fun_prop) ha.continuousAt hp.ne'
    have hb : ContinuousAt (fun z : State E => A M z.1 z.2) (Q,V) := by
      unfold A coeff
      exact ContinuousAt.div (by fun_prop) ha.continuousAt hp.ne'
    exact (hc.sub hb).mul ha.sqrt.continuousAt
  exact ht.continuousAt.div ha.sqrt.continuousAt (sqrt_pos.mpr hp).ne'

theorem Strict.near (h : Strict M Q V) (hq : triangle Q) :
    ∀ᶠ z : State E in 𝓝 (Q,V), Strict M z.1 z.2 := by
  obtain ⟨ha,hb⟩ := signs_cont M hq V
  exact (((gap_cont.comp continuous_fst).continuousAt (x := (Q,V))).eventually
    (gt_mem_nhds h.1)).and ((ha.eventually (lt_mem_nhds h.2.1)).and (hb.eventually (gt_mem_nhds h.2.2)))

omit [InnerProductSpace ℝ E] in
lemma Guard.near (h : Guard M Q) : ∀ᶠ X in 𝓝 Q, Guard M X := by
  have ha : Continuous (fun X : Bodies E => (M.m₃-M.m₁)*d13 X) := by unfold d13;fun_prop
  have hb : Continuous (fun X : Bodies E => (M.m₁+M.m₃)*(d12 X-d23 X)) := by unfold d12 d23;fun_prop
  filter_upwards [(ha.continuousAt (x := Q)).eventually_lt hb.continuousAt h.2.2] with X hX
  exact ⟨h.1,h.2.1,hX⟩

end ThreeBody.Release
