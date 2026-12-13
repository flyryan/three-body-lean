module

public import ThreeBody.DelayNecessary

/-! # Every time above the limit gives a unique first fall -/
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

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill Slice

lemma match_time (A : Axes E) (M : Masses) (hs : s ∈ lineSet) (hp : Hill.positive s)
    (ht : delay A M s < T) :
    ∃ h ∈ Ioo (0:ℝ) (gauge A M s)⁻¹,
      elapsed A M one_pos (h • s) = T * factor h := by
  let a := (gauge A M s)⁻¹
  have H := gauge_defined A M hp hs.1
  have ha : 0 < a := H.pos
  have hi (x) (hx : x ∈ Icc 0 a) : x • s ∈ closure (possible E M 1) :=
    (H.limit _ hx.1).mpr hx.2
  let f (x : ℝ) := elapsed A M one_pos (x • s) - T * factor x
  have hc : ContinuousOn f (Icc 0 a) :=
    ((elapsed_cont A M one_pos).comp (continuous_id.smul continuous_const).continuousOn hi).sub
      (factor_cont.continuousOn.const_mul T)
  have h₀ : 0 < f 0 := by
    have hh := (elapsed_bounds A M one_pos (hi 0 (left_mem_Icc.mpr ha.le))).1
    simpa only [f,factor,zero_mul,mul_zero,sub_zero] using hh
  have h₁ : f a < 0 := by
    have hw : elapsed A M one_pos (a • s) / factor a = delay A M s := by
      rw [delay];unfold a;rw [factor_inv,div_inv_eq_mul]
    exact sub_neg.mpr ((div_lt_iff₀ (factor_pos ha)).mp (hw.trans_lt ht))
  obtain ⟨h,hh,hg⟩ := intermediate_value_Icc' ha.le hc
    (show (0:ℝ) ∈ Icc (f a) (f 0) from ⟨h₁.le,h₀.le⟩)
  have hh₀ := hh.1.lt_of_ne (fun e => h₀.ne' (e.symm ▸ hg))
  have hh₁ := hh.2.lt_of_ne (fun e => h₁.ne (e ▸ hg))
  exact ⟨h,⟨hh₀,hh₁⟩,sub_eq_zero.mp hg⟩

theorem later_ticket (A : Axes E) (M : Masses) (hq : lineup Q)
    (hp : Hill.positive (distances Q)) (ht : delay A M (distances Q) < T) :
    ∃ h ∈ Ioo (0:ℝ) (gauge A M (distances Q))⁻¹, ticket M Q T (-h) := by
  have hs := line_mem hq
  obtain ⟨h,hh,he⟩ := match_time A M hs hp ht
  have hu := ((gauge_defined A M hp hs.1).inside h hh.1.le).mpr hh.2
  have ho := (normalize_record A M hh.1 _).1.mpr hu
  have hw := clock_ticket A M hh.1 (Q := Q) ho
  rw [energy_clock A M hh.1 (subset_closure hu),he,mul_div_cancel_right₀ _ (factor_pos hh.1).ne'] at hw
  exact ⟨h,hh,hw⟩

theorem first_time_iff (A : Axes E) (M : Masses) (hq : lineup Q) (T : ℝ) :
    DatedLine M T Q ↔ delay A M (distances Q) < T := by
  refine ⟨necessary_time A hq,fun ht => ?_⟩
  by_cases hp : Hill.positive (distances Q)
  · obtain ⟨_,_,H⟩ := later_ticket A M hq hp ht
    exact ticket_date hq H
  rw [delay_zero A M hp] at ht
  exact dated_collision A M hq hp ht

theorem timing (A : Axes E) (M : Masses) (hq : lineup Q) :
    {T : ℝ | DatedLine M T Q} = Ioi (delay A M (distances Q)) ∧
    (delay A M (distances Q) = 0 ↔ ¬ Hill.positive (distances Q)) ∧
    ∀ T > delay A M (distances Q), ∃! y : Triple,
      ∃ q v, FirstContact M T q v ∧ q T = Q ∧ distances (q 0) = y := by
  exact ⟨Set.ext (first_time_iff A M hq),
    ⟨fun he hp => (delay_positive A M hp (line_mem hq).1).ne' he,delay_zero A M⟩,
    fun _ ht => unique_release ((first_time_iff A M hq _).mpr ht)⟩

end Edge

end ThreeBody.Release
