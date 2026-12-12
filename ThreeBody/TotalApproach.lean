module

public import ThreeBody.Momentum

/-! # Explicit hypotheses for an approach to collision with earlier alignments -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Sundman

def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

/-- Agreement at all ordinary times, including time zero. At a two-body
collision the value of the extension is determined by continuity. -/
def Extends (T : ℝ) (q : ℝ → Bodies E) (f : ℝ → ℝ) :=
  ∃ g : ℝ → ℝ, ContinuousOn g (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T, ordinary (q t) → g t = f t

/-- A candidate approach to first total collision, permitting arbitrary
lineups. Earlier binary encounters must have ordinary times immediately
afterward. The energy, radial momentum and angular momenta must have
continuous extensions. Constancy of any of these is not assumed. -/
structure Total (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  start : ordinary (q 0)
  positions : ContinuousOn q (Icc 0 T)
  velocities : Tendsto v (𝓝[>] 0) (𝓝 (v 0))
  finish : (q T).1 = (q T).2.1 ∧ (q T).2.1 = (q T).2.2
  earlier : ∀ t ∈ Ico 0 T, 0 < M.spread (q t)
  pieces : Pieces T (fun t => ordinary (q t))
  speed : ∀ t ∈ Ioo 0 T, ordinary (q t) → HasDerivAt q (v t) t
  newton : ∀ t ∈ Ioo 0 T, ordinary (q t) → HasDerivAt v (M.accel (q t)) t
  energy : Extends T q (fun s => M.energyOf (q s) (v s))
  radial : Extends T q (fun s => M.relative (q s) (v s))
  angular : ∀ u z, Extends T q (fun s => M.angular (q s) (v s) u z)

lemma regular_columns (F : Gaps) (h : ordinary Q) :
    F.frame.Regular (F.project Q).1 (F.project Q).2 := by
  rw [←F.regular_iff]
  simp only [Gaps.project,F.ux,F.wx]
  exact h

omit [InnerProductSpace ℝ E] in
lemma ordinary_near (hq : ContinuousAt q t) (ht : ordinary (q t)) :
    ∀ᶠ s in 𝓝 t, ordinary (q s) := by
  have a := hq.snd.fst.sub hq.fst
  have b := hq.snd.snd.sub hq.snd.fst
  filter_upwards [a.norm.eventually (lt_mem_nhds ht.1),b.norm.eventually (lt_mem_nhds ht.2.1),
    (a.add b).norm.eventually (lt_mem_nhds ht.2.2)] with s ha hb hc
  exact ⟨ha,hb,hc⟩

namespace Total
variable (H : Total M T q v)
include H

/-- Even with earlier binary singularities allowed, the supplied initial
velocity is the actual right derivative of the physical positions. -/
theorem starting_velocity : HasDerivWithinAt q (v 0) (Ici 0) 0 := by
  obtain ⟨s,hs,hg⟩ := H.pieces 0 (left_mem_Ico.mpr H.time)
  have hi : Ioo 0 (min s T) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (lt_min hs H.time)
  have sub : Ioo 0 (min s T) ⊆ Icc 0 T :=
    fun _ ht => ⟨ht.1.le,(ht.2.trans_le (min_le_right _ _)).le⟩
  have hd (u : ℝ) (hu : u ∈ Ioo 0 (min s T)) : HasDerivAt q (v u) u :=
    H.speed u ⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
      (hg u ⟨hu.1,hu.2.trans_le (min_le_left _ _)⟩)
  refine hasDerivWithinAt_Ici_of_tendsto_deriv
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    ((H.positions 0 (left_mem_Icc.mpr H.time.le)).mono sub) hi ?_
  apply H.velocities.congr'
  filter_upwards [hi] with u hu
  exact (hd u hu).deriv.symm

theorem equations (h : M.Represents F) (ht : t ∈ Ioo 0 T) (hg : ordinary (q t)) :
    Dynamics F.frame 0 1 (massColumns F q v) t := by
  have hv := F.project_deriv (H.speed _ ht hg)
  have ha := F.project_deriv (H.newton _ ht hg)
  rw [M.project_accel h] at ha
  refine ⟨Variational.safe_zero (regular_columns F hg),hv.fst,hv.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    exact ha.fst
  rw [F.frame.matrix_zero]
  exact ha.snd

theorem same_near {g f : ℝ → ℝ}
    (he : ∀ t ∈ Ico 0 T, ordinary (q t) → g t = f t)
    (ht : t ∈ Ioo 0 T) (hg : ordinary (q t)) : g =ᶠ[𝓝 t] f := by
  filter_upwards [ordinary_near (H.speed _ ht hg).continuousAt hg,Ioo_mem_nhds ht.1 ht.2]
    with s hs ha
  exact he _ (Ioo_subset_Ico_self ha) hs

theorem conservation (ht : t ∈ Ico 0 T) (hg : ordinary (q t)) :
    M.energyOf (q t) (v t) = M.energyOf (q 0) (v 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨e,hc,he⟩ := H.energy
  dsimp only at he
  rw [←he _ ht hg,←he _ (left_mem_Ico.mpr H.time) H.start]
  refine H.pieces.conserved hc ?_ ht
  intro s hs hr
  have hv := ((H.equations h hs hr).energy).div_const 2
  simp only [one_mul,Euler.soft_zero,zero_div] at hv
  apply hv.congr_of_eventuallyEq
  filter_upwards [H.same_near (f := fun u => M.energyOf (q u) (v u)) he hs hr] with u hu
  rw [hu,M.energy_eq h,launchEnergy]
  simp only [Path.energy2,massColumns]
  ring

theorem momentum (ht : t ∈ Ico 0 T) (hg : ordinary (q t)) (u z : E) :
    M.angular (q t) (v t) u z = M.angular (q 0) (v 0) u z := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨j,hc,hj⟩ := H.angular u z
  dsimp only at hj
  rw [←hj _ ht hg,←hj _ (left_mem_Ico.mpr H.time) H.start]
  refine H.pieces.conserved hc ?_ ht
  intro s hs hr
  apply ((H.equations h hs hr).angular u z).congr_of_eventuallyEq
  filter_upwards [H.same_near (f := fun a => M.angular (q a) (v a) u z) hj hs hr] with w hw
  exact hw.trans (Masses.angular_eq h q v u z w)

end Total
end Sundman

end ThreeBody
