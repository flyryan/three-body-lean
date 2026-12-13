module

public import ThreeBody.LineDelay

/-! # A true release needs strictly more than the limiting time -/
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
variable {e : ℝ}

lemma clock_ticket (A : Axes E) (M : Masses) (hh : 0 < h)
    (hp : distances Q ∈ possible E M h) :
    ticket M Q (elapsed A M hh (distances Q)) (-h) := by
  obtain ⟨X,hX⟩ := hp
  obtain ⟨q,v,H,he,_,hd⟩ := actual_motion A X
  obtain ⟨R,a,ha⟩ := (distances_eq.mp (hd.trans hX)).placement
  rw [elapsed_eq hh (point A X) hX]
  exact ⟨_,_,(H.place R a).toContact,ha,by rw [(place_distances R a _).binding M,he]⟩

lemma ticket_clock (A : Axes E) (hq : lineup Q) (hh : 0 < h) (H : ticket M Q T (-h)) :
    distances Q ∈ possible E M h ∧ T = elapsed A M hh (distances Q) := by
  have he := (attainable_energy A M hq hh).mp ⟨T,H⟩
  have hp := (gauge_range A M hh (line_mem hq)).1.mpr he
  exact ⟨hp,(H.energy (clock_ticket A M hh hp)).mpr rfl⟩

theorem above_delay (A : Axes E) (hq : lineup Q) (H : ticket M Q T e) :
    delay A M (distances Q) < T := by
  by_cases hp : Hill.positive (distances Q)
  · have hs := line_mem hq
    have hh : 0 < -e := neg_pos.mpr H.negative
    obtain ⟨hu,ht⟩ := ticket_clock A hq hh (M := M) (T := T) (by rwa [neg_neg])
    have hg := (gauge_range A M hh hs).1.mp hu
    have hx := gauge_positive A M hp hs.1
    have hm : -e < (gauge A M (distances Q))⁻¹ := by
      rwa [← one_div,lt_div_iff₀ hx]
    have hl := (normalize_record A M (inv_pos.mpr hx) _).2.mpr (last_record A M hs)
    rw [ht,delay_clock A M hp hs.1]
    exact elapsed_order A A hh _ (subset_closure hu) hl hp hm
  obtain ⟨_,_,H,_,_⟩ := H
  rw [delay_zero A M hp]
  exact H.time

theorem necessary_time (A : Axes E) (hq : lineup Q) (H : DatedLine M T Q) :
    delay A M (distances Q) < T := by
  obtain ⟨q,v,H,he,_⟩ := H
  exact above_delay A hq (e := -M.binding (q 0)) ⟨q,v,H.toContact,he,rfl⟩

omit [ProperSpace E] in
theorem ticket_date (hq : lineup Q) (H : ticket M Q T e) : DatedLine M T Q := by
  obtain ⟨q,v,H,he,_⟩ := H
  exact date_of_lengths ⟨H,he.symm ▸ hq⟩ (congrArg distances he)

end Edge

end ThreeBody.Release
