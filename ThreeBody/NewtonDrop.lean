module

public import ThreeBody.LocalFlow
public import ThreeBody.Relabel

/-! # Releasing three masses from rest at an ordinary triangle -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E}

abbrev State (E : Type*) := Bodies E × Bodies E

def field (M : Masses) (z : State E) : State E := (z.2,M.accel z.1)

lemma pull_smooth {g : Bodies E → E} (hg : ContDiffAt ℝ 1 g Q) (hn : 0 < ‖g Q‖) :
    ContDiffAt ℝ 1 (fun q => pull (g q)) Q := by
  have h := ((hg.norm ℝ (norm_pos_iff.mp hn)).pow 3).inv (pow_ne_zero 3 hn.ne')
  exact h.smul hg

theorem accel_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 M.accel Q := by
  unfold Sundman.ordinary Gaps.regular at h
  rw [gap_sum] at h
  have a := pull_smooth (g := fun q : Bodies E => q.2.1-q.1) (Q := Q) (by fun_prop) h.1
  have b := pull_smooth (g := fun q : Bodies E => q.2.2-q.2.1) (Q := Q) (by fun_prop) h.2.1
  have c := pull_smooth (g := fun q : Bodies E => q.2.2-q.1) (Q := Q) (by fun_prop) h.2.2
  unfold Masses.accel
  fun_prop

theorem field_regular (M : Masses) (h : Sundman.ordinary Q) :
    ContDiffAt ℝ 1 (field M) (Q,V) :=
  contDiffAt_snd.prodMk ((accel_regular M h).comp (Q,V) contDiffAt_fst)

theorem field_smooth (M : Masses) (hq : triangle Q) : ContDiffAt ℝ 1 (field M) (Q,V) := by
  exact field_regular M (Sundman.ordinary_triangle M hq)

theorem nearby_triangle (hq : triangle Q) : ∀ᶠ q in 𝓝 Q, triangle q := by
  unfold triangle Variational.independent leftGap rightGap at *
  exact (show Continuous (fun q : Bodies E =>
    ‖q.2.1-q.1‖^2 * ‖q.2.2-q.2.1‖^2 - ⟪q.2.1-q.1,q.2.2-q.2.1⟫^2) by
      fun_prop).continuousAt.eventually (lt_mem_nhds hq)

/-- The endpoints lie in an ordinary Newtonian motion. All three
velocities are zero at time zero. -/
structure Drop (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  rank : ∀ t ∈ Icc 0 T, triangle (q t)
  speed : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Icc 0 T, HasDerivAt v (M.accel (q t)) t

theorem from_rest [CompleteSpace E] (M : Masses) (hq : triangle Q)
    {P : State E → Prop} (hp : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), P z) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ X in 𝓝 Q, ∃ q v : ℝ → Bodies E, q 0 = X ∧ Drop M T q v ∧
      ∀ t ∈ Icc 0 T, P (q t,v t) := by
  have hq' : ∀ᶠ z in 𝓝 (Q,(0 : Bodies E)), triangle z.1 :=
    (continuous_fst.tendsto (Q,(0:Bodies E))).eventually (nearby_triangle hq)
  obtain ⟨T,hT,h⟩ := flow_near (field_smooth M hq) (hq'.and hp)
  have hpair : Tendsto (fun X : Bodies E => (X,(0:Bodies E))) (𝓝 Q) (𝓝 (Q,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨T,hT,?_⟩
  filter_upwards [hpair.eventually h] with X hX
  obtain ⟨z,hz,hz'⟩ := hX
  exact ⟨fun t => (z t).1,fun t => (z t).2,congrArg Prod.fst hz,
    ⟨hT,congrArg Prod.snd hz,fun t ht => (hz' t ht).1.1,
      fun t ht => (hz' t ht).2.fst,fun t ht => (hz' t ht).2.snd⟩,
    fun t ht => (hz' t ht).1.2⟩

end ThreeBody.Release
