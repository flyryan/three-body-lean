module

public import ThreeBody.ImpactContinuity

/-! # A continuous clock covering both finite and infinite first alignment times -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {Z : State E}

/- Zero for an infinite wait, otherwise one divided by one plus the waiting time. -/
open Classical in
def clockValue (M : Masses) (Z : State E) : ℝ :=
  if HitsLine M Z then (1+untilLine M Z)⁻¹ else 0

lemma HitsLine.time_pos (H : HitsLine M Z) : 0 < untilLine M Z := by
  obtain ⟨_,_,_,G⟩ := H.endpoints
  exact G.time

lemma HitsLine.clock_pos (H : HitsLine M Z) : 0 < clockValue M Z := by
  rw [clockValue,ite_eq_left H]
  exact inv_pos.mpr (add_pos one_pos H.time_pos)

theorem Forever.clock_zero (H : Forever M Z) : clockValue M Z = 0 :=
  ite_eq_right (fun h : HitsLine M Z => H.unbounded h.bounded)

variable [CompleteSpace E]

theorem clock_zero_iff (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2) :
    clockValue M Z = 0 ↔ Forever M Z := by
  refine ⟨fun h => ?_,Forever.clock_zero⟩
  rcases dichotomy hq hn with ⟨G,_⟩|⟨G,_⟩
  · exact False.elim (G.clock_pos.ne' h)
  exact G

theorem clock_continuous (hq : triangle Z.1) (hn : NoSpin M Z.1 Z.2) :
    ContinuousWithinAt (clockValue M) (stillSet M) Z := by
  rcases dichotomy hq hn with ⟨H,_⟩|⟨H,_⟩
  · have hc : Tendsto (untilLine M) (𝓝[stillSet M] Z) (𝓝 (untilLine M Z)) := H.time_continuous hn
    rw [ContinuousWithinAt,show clockValue M Z = (1+untilLine M Z)⁻¹ from ite_eq_left H]
    apply Tendsto.congr' _ ((hc.const_add 1).inv₀ (add_pos one_pos H.time_pos).ne')
    filter_upwards [H.near hn] with Y hY
    exact (show clockValue M Y = (1+untilLine M Y)⁻¹ from ite_eq_left hY).symm
  rw [ContinuousWithinAt,H.clock_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(H.near ε⁻¹).filter_mono nhdsWithin_le_nhds] with Y hY
  rw [Real.dist_eq,sub_zero,clockValue]
  split
  next h =>
    rw [abs_of_pos (inv_pos.mpr (add_pos one_pos h.time_pos))]
    exact (inv_lt_comm₀ (add_pos one_pos h.time_pos) hε).mpr
      ((hY h).trans (lt_add_of_pos_left _ one_pos))
  next => rwa [abs_zero]

end ThreeBody.Release
