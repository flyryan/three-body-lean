module

public import ThreeBody.CollapseClock

/-! # The parabolic equilateral case attains the time bound -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Sundman
namespace Approach
variable {T k : ℝ} {good : ℝ → Prop} {I W K : ℝ → ℝ}

/-- With equality in the initial radial bound at zero energy, the
three-quarter power of the inertia decreases at its slowest allowed rate. -/
theorem sharp (H : Approach T 0 good I W K) (hp : 0 < k)
    (hk : ∀ t ∈ Ioo 0 T, good t → k ≤ (K t/2-0) * Real.sqrt (I t))
    (h₀ : (W 0)^2 = 2*k*Real.sqrt (I 0)) :
    3*Real.sqrt (2*k)/2 * T = clock (I 0) := by
  refine le_antisymm (H.clock_bound le_rfl hp hk) ?_
  let f := fun t => clock (I t)
  have hc : ContinuousOn f (Icc 0 T) := H.size.sqrt.mul H.size.sqrt.sqrt
  have hh : -(3*Real.sqrt (2*k)/2)*(T-0) ≤ f T-f 0 := by
    apply H.pieces.slope le_rfl le_rfl H.time.le hc
    intro t ht hg
    have hu := Ioo_subset_Ico_self ht
    have hi := H.positive _ hu
    refine ⟨_,?_,clock_derivative hi (H.size_deriv _ ht hg)⟩
    have hm := H.comparison le_rfl hk (left_mem_Ico.mpr H.time) hu hu.1
    simp only [zero_mul,add_zero,h₀] at hm
    have hs : 0 < Real.sqrt (Real.sqrt (I t)) := by positivity
    have hd : -(W t) ≤ Real.sqrt (2*k)*Real.sqrt (Real.sqrt (I t)) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [neg_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (Real.sqrt_nonneg _)]
      linarith only [hm]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hd]
  simpa [f,clock,H.collision] using hh

end Approach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

theorem Total.parabolic_clock (H : Total M T q v) (heq : Uniform.equilateral (q 0))
    (he : M.energyOf (q 0) (v 0) = 0) :
    T = 2 * clock (M.spread (q 0)) / (3 * Real.sqrt (2*kappa M)) := by
  have hh : EventuallyCollides M (q 0) (v 0) := ⟨T,q,v,H,rfl,rfl⟩
  have hv := hh.contracts heq he.ge
  obtain ⟨_,hl,hr⟩ := explicit_rate M (size_pos M H.start) hv
  have hkin := contracts.kinetic M hl hr
  unfold rate at hkin
  have hi := size_pos M H.start
  have hs : M.inward (q 0) (v 0)^2 = M.spread (v 0)*M.spread (q 0) := by
    rw [hkin]
    field_simp
  obtain ⟨W,hw,A⟩ := H.scalar
  rw [he] at A
  have hk : ∀ t ∈ Ioo 0 T, ordinary (q t) →
      kappa M ≤ (M.spread (v t) / 2 - 0) * Real.sqrt (M.spread (q t)) := by
    intro t ht hg
    have hc := (H.conservation (Ioo_subset_Ico_self ht) hg).trans he
    rw [←hc]
    simp only [Masses.energyOf,sub_sub_cancel]
    exact minimum M hg
  have h₀ : (W 0)^2 = 2*kappa M*Real.sqrt (M.spread (q 0)) := by
    rw [hw,←neg_sq,←Masses.inward,hs,at_equilateral M H.start heq]
    unfold Masses.energyOf at he
    linarith only [congrArg (fun x => x*M.spread (q 0)) he,
      congrArg (fun x => M.binding (q 0)*x) (Real.sq_sqrt hi.le)]
  have hp := kappa_pos M
  apply (eq_div_iff (by positivity)).mpr
  linarith only [A.sharp hp hk h₀]

end Sundman

end ThreeBody
