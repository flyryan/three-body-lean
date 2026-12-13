module

public import ThreeBody.OrbitSides

/-! # Continuity of the collision curve without differentiating a singular endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma open_tail {P : ℝ → Prop} (h : ∀ᶠ e in 𝓝[>] (0:ℝ), P e) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ x in 𝓝 e, P x := by
  have hh := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,hh.filter_mono nhdsWithin_le_nhds] with e he h'
  filter_upwards [Ioi_mem_nhds (show 0 < e from he),h'] with x hx hi
  exact hi hx

variable [CompleteSpace E]

theorem binary_continuous (A : Axes E) (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ContinuousAt (binaryAngle A M) e := by
  filter_upwards [angle_spec A M,switch_interval A M,open_tail (switch_interval A M),
    self_mem_nhdsWithin] with e he hs hh hp
  have h := abs_lt.mp he.1
  have cont (c) (hc : |c| < 1) : ContinuousAt (fun x => reading A M x c) e :=
    (reading_cont A M (show 0 < e from hp) hc).comp (f := fun x => (x,c)) (x := e)
      (continuousAt_id.prodMk_nhds continuousAt_const)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨c,hc,hc'⟩ := exists_between (max_lt ha h.1)
    have hab := max_lt_iff.mp hc
    have hq := abs_lt.mpr ⟨hab.2,hc'.trans h.2⟩
    have hn := (hs _ hq).1 hc'
    filter_upwards [hh,(cont c hq).eventually (gt_mem_nhds hn)] with x hx hxn
    exact hab.1.trans_le (le_of_not_gt fun h' => (hx _ hq).2 h' |>.not_ge (le_of_lt hxn))
  intro a ha
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min ha h.2)
  have hab := lt_min_iff.mp hc'
  have hq := abs_lt.mpr ⟨h.1.trans hc,hab.2⟩
  have hn := (hs _ hq).2 hc
  filter_upwards [hh,(cont c hq).eventually (lt_mem_nhds hn)] with x hx hxn
  exact lt_of_le_of_lt (le_of_not_gt fun h' => (hx _ hq).1 h' |>.not_ge (le_of_lt hxn)) hab.1

theorem binary_origin (A : Axes E) (M : Masses) :
    Tendsto (binaryAngle A M) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := (binary_slope A M).mul
    (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact div_mul_cancel₀ _ (show 0 < x from hx).ne'

end Far

end ThreeBody.Release
