module

public import ThreeBody.SmallTarget
public import ThreeBody.ChangeScale

/-! # An intermediate value argument along each ray of distances -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M 1)

/-- Along a reachable segment of a ray, measured durations take all
sufficiently large values when converted back to physical time. -/
theorem match_clock [CompleteSpace E] (s : Triple) (hb : 0 < b) (T : ℝ)
    (f : ℝ → Domain E M 1 × unitInterval)
    (hc : ContinuousOn f (Ioc 0 b)) (hf : ∀ a ∈ Ioc 0 b, P.sample (f a) = a • s)
    (hl : P.clock (f b) ≤ factor b * T) :
    ∃ a ∈ Ioc 0 b, P.clock (f a) = factor a * T := by
  obtain ⟨d,hd,ht⟩ := first_scale M s hb T
  have hh : factor d * T ≤ P.clock (f d) := by
    by_contra! hn
    have hw := P.price zero_lt_one (f d)
    rw [hf d ⟨hd.1,hd.2.le⟩] at hw
    have h₁ := sqrt_le_sqrt (mul_le_mul_of_nonneg_right hn.le (lengthCost_pos M zero_lt_one).le)
    exact ht.not_ge (hw.trans (add_le_add_left h₁ _))
  obtain ⟨a,ha,he⟩ := isPreconnected_Ioc.intermediate_value₂
    (show d ∈ Ioc 0 b from ⟨hd.1,hd.2.le⟩) (right_mem_Ioc.mpr hb)
    (factor_cont.mul continuous_const).continuousOn (P.clock_cont.comp_continuousOn hc) hh hl
  exact ⟨a,ha,he.symm⟩

open Hill
variable [ProperSpace E]

def along (A : Axes E) (s : Triple) (a : ℝ) := P.read A zero_lt_one (a • s)

lemma along_spec (A : Axes E) (hg : genuine E s) (ha : a ∈ Ioc 0 (Hill.potential M s)) :
    P.sample (P.along A s a) = a • s := by
  apply P.read_spec
  rw [P.reachable_iff zero_lt_one (hg.scale ha.1),scaled_potential]
  exact (one_le_div ha.1).mpr ha.2

lemma along_cont (A : Axes E) (hg : genuine E s) :
    ContinuousOn (P.along A s) (Ioc 0 (Hill.potential M s)) := by
  intro a ha
  have hu : 1 ≤ Hill.potential M (a • s) := by
    rw [scaled_potential]
    exact (one_le_div ha.1).mpr ha.2
  apply (P.read_continuous A zero_lt_one (hg.scale ha.1) hu).comp
    (f := fun d : ℝ => d • s) (continuous_id.smul continuous_const).continuousWithinAt
  exact fun d hd => ⟨_,P.along_spec A hg hd⟩

theorem any_duration (A : Axes E) (hg : genuine E s) (ht : 0 < T) :
    ∃ a ∈ Ioc 0 (Hill.potential M s), P.clock (P.along A s a) = factor a * T := by
  have hb := potential_pos M (hg.ordinary M)
  apply P.match_clock s hb T _ (P.along_cont A hg) (fun _ h => P.along_spec A hg h)
  rw [along,P.duration_zero A zero_lt_one (hg.scale hb)
    (by rw [scaled_potential,div_self hb.ne'])]
  exact (mul_pos (factor_pos hb) ht).le

end Family

end Slice

end ThreeBody.Release
