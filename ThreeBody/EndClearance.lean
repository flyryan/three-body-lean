module

public import ThreeBody.ClosedRelease

/-! # An ordinary arrival keeps a limiting fall clear of all collisions -/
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

def leastSide (s : Triple) := min s.1 (min s.2.1 s.2.2)

lemma least_cont : Continuous leastSide := by unfold leastSide;fun_prop
lemma least_pos_iff (s : Triple) : 0 < leastSide s ↔ Hill.positive s := by
  simp only [leastSide,lt_min_iff,Hill.positive]
lemma separated_iff (a : ℝ) (s : Triple) : a ≤ leastSide s ↔ SeparatedBy a s := by
  simp only [leastSide,le_min_iff,SeparatedBy]

lemma compact_floor {f : ℝ → ℝ} (ht : 0 < T)
    (hc : ∀ t ∈ Ico 0 T, ContinuousAt f t) (hp : ∀ t ∈ Ico 0 T, 0 < f t)
    (he : Tendsto f (𝓝[<] T) (𝓝 a)) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico 0 T, d < f t := by
  have hb := (he.eventually (lt_mem_nhds (half_lt_self ha))).and (Ioo_mem_nhdsLT ht)
  obtain ⟨r,hr,hh⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hb
  obtain ⟨u,hu,hu'⟩ := exists_between hr
  have hx : 0 < u := (hh (show u ∈ Ioo r T from ⟨hu,hu'⟩)).2.1
  have hf (t : ℝ) (h : t ∈ Icc 0 u) : t ∈ Ico 0 T := ⟨h.1,h.2.trans_lt hu'⟩
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hx.le)
    (f := f) (fun t h => (hc _ (hf t h)).continuousWithinAt)
  have hn := hp w (hf w hw)
  refine ⟨min (f w/2) (a/2),lt_min (half_pos hn) (half_pos ha),?_⟩
  intro t ht'
  rcases le_or_gt t u with h|h
  · exact lt_of_le_of_lt (min_le_left _ _) ((half_lt_self hn).trans_le (hm ⟨ht'.1,h⟩))
  exact lt_of_le_of_lt (min_le_right _ _) (hh (show t ∈ Ioo r T from ⟨hu.trans h,ht'.2⟩)).1

theorem full_clearance {f : ℝ → Triple} (ht : 0 < T)
    (hc : ∀ t ∈ Ico 0 T, ContinuousAt f t)
    (hp : ∀ t ∈ Ico 0 T, Hill.positive (f t)) (he : Tendsto f (𝓝[<] T) (𝓝 s))
    (hs : Hill.positive s) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ico 0 T, d < leastSide (f t) :=
  compact_floor ht (fun t h => least_cont.continuousAt.comp (hc t h))
    (fun t h => (least_pos_iff _).mpr (hp t h)) ((least_cont.tendsto s).comp he)
    ((least_pos_iff _).mpr hs)

end Edge

end ThreeBody.Release
