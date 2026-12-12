module

public import ThreeBody.PureContraction

/-! # A complete starting-velocity test for an equilateral triangle at nonnegative energy -/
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

lemma ordinary_triangle (M : Masses) (h : triangle Q) : ordinary Q := by
  obtain ⟨F,_⟩ := M.exists_euler
  have hh := ((F.triangle_iff _).mpr h).regular F.frame
  rw [← F.regular_iff] at hh
  simp only [Gaps.project,F.ux,F.wx] at hh
  exact hh

/-- The angular and size conditions are necessary even if a launch is
allowed to pass through alignments and earlier binary collisions. -/
theorem EventuallyCollides.test (H : EventuallyCollides M Q V) (he : 0 ≤ M.energyOf Q V) :
    (∀ u z, M.angular Q V u z = 0) ∧ 0 < M.inward Q V ∧
    2*M.energyOf Q V*M.spread Q + 2*kappa M * Real.sqrt (M.spread Q) ≤
      M.inward Q V ^ 2 := by
  obtain ⟨T,q,v,h,rfl,rfl⟩ := H
  exact ⟨h.zero_angular,h.inward_start he,h.radial_bound he⟩

theorem EventuallyCollides.contracts (H : EventuallyCollides M Q V)
    (heq : Uniform.equilateral Q) (he : 0 ≤ M.energyOf Q V) : contracts Q V := by
  obtain ⟨_,hd,h⟩ := H.test he
  obtain ⟨T,q,v,hf,rfl,rfl⟩ := H
  apply equality_case (size_pos M hf.start) hd
  rw [at_equilateral M hf.start heq,Masses.energyOf] at h
  have hh := Real.sq_sqrt (size_pos M hf.start).le
  linarith only [h,congrArg (fun x => M.binding (q 0) * x) hh]

/-- Explicit candidate rate in physical coordinates. -/
def rate (M : Masses) (Q V : Bodies E) := M.inward Q V / M.spread Q

lemma explicit_rate (M : Masses) (hi : 0 < M.spread Q) (h : contracts Q V) :
    0 < rate M Q V ∧ leftGap V = (-(rate M Q V)) • leftGap Q ∧
      rightGap V = (-(rate M Q V)) • rightGap Q := by
  obtain ⟨c,hc,h₁,h₂⟩ := h
  have hh : rate M Q V = c := by
    apply (div_eq_iff hi.ne').mpr
    have h₃ : V.2.2-V.1 = (-c) • (Q.2.2-Q.1) := by
      rw [←gap_sum,←gap_sum,h₁,h₂,smul_add]
    unfold leftGap at h₁
    unfold rightGap at h₂
    simp only [Masses.spread,Masses.inward,Masses.relative,h₁,h₂,h₃,real_inner_smul_right]
    ring
  exact hh.symm ▸ (show 0 < c ∧ leftGap V = (-c) • leftGap Q ∧
    rightGap V = (-c) • rightGap Q from ⟨hc,h₁,h₂⟩)

variable [ProperSpace E]

/-- For an equilateral placement and nonnegative centered energy, a pair
of relative-velocity equalities suffices to decide the launch. The reverse
implication supplies a direct fall with the specified center velocity. -/
theorem direct_of_contracts (hq : triangle Q) (heq : Uniform.equilateral Q)
    (he : 0 ≤ M.energyOf Q V) (hv : contracts Q V) :
    ∃ T, Collapse M Q (M.center V) T V := by
  obtain ⟨⟨T,U⟩,⟨hu,hee⟩,_⟩ := physical_energy M hq (M.center V) he
  change Collapse M Q (M.center V) T U at hu
  change M.energyOf Q U = M.energyOf Q V at hee
  have ht := (of_direct hu).contracts heq (hee.symm ▸ he)
  have hh := ht.unique hv (size_pos M (ordinary_triangle M hq)) hu.1 hee
  exact ⟨T,hh ▸ hu⟩

theorem equilateral_iff (hq : triangle Q) (heq : Uniform.equilateral Q)
    (he : 0 ≤ M.energyOf Q V) : EventuallyCollides M Q V ↔ contracts Q V := by
  refine ⟨fun H => H.contracts heq he,fun h => ?_⟩
  obtain ⟨_,hv⟩ := direct_of_contracts hq heq he h
  exact of_direct hv

/-- An initial-data test with no unknown speed, duration or trajectory
on the right. It requires exact equality in the input number system. -/
theorem equilateral_test (hq : triangle Q) (heq : Uniform.equilateral Q)
    (he : 0 ≤ M.energyOf Q V) :
    EventuallyCollides M Q V ↔ 0 < rate M Q V ∧
      leftGap V = (-(rate M Q V)) • leftGap Q ∧
      rightGap V = (-(rate M Q V)) • rightGap Q := by
  rw [equilateral_iff hq heq he]
  exact ⟨explicit_rate M (size_pos M (ordinary_triangle M hq)),fun h => ⟨_,h⟩⟩

/-- The uniqueness is for initial velocities. No absence of earlier
alignments or two-body collisions is assumed in the solution class. -/
theorem equilateral_energy (M : Masses) (hq : triangle Q) (heq : Uniform.equilateral Q)
    (b : E) {e : ℝ} (he : 0 ≤ e) :
    ∃! V, M.center V = b ∧ M.energyOf Q V = e ∧ EventuallyCollides M Q V := by
  obtain ⟨⟨T,V⟩,⟨hv,hev⟩,_⟩ := physical_energy M hq b he
  change Collapse M Q b T V at hv
  change M.energyOf Q V = e at hev
  refine ⟨V,⟨hv.1,hev,of_direct hv⟩,?_⟩
  rintro U ⟨hb,heu,hu⟩
  exact (hu.contracts heq (heu.symm ▸ he)).unique
    ((of_direct hv).contracts heq (hev.symm ▸ he))
    (size_pos M (ordinary_triangle M hq)) (hb.trans hv.1.symm) (heu.trans hev.symm)

end Sundman

end ThreeBody
