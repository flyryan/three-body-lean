module

public import ThreeBody.LineRescale

/-! # One test for every negative energy, including collisions -/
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

open Slice Hill

theorem gauge_range (A : Axes E) (M : Masses) (hh : 0 < h) (hs : s ∈ lineSet) :
    (s ∈ possible E M h ↔ h * gauge A M s < 1) ∧
    (s ∈ closure (possible E M h) ↔ h * gauge A M s ≤ 1) ∧
    (s ∈ outline E M h ↔ h * gauge A M s = 1) := by
  obtain ⟨hi,hc⟩ := normalize_record A M hh s
  obtain ⟨ho,hp⟩ := gauge_test A M hs hh.le
  rw [outline_eq A M hh,Set.mem_sdiff,hi,hc,ho,hp,not_lt]
  exact ⟨Iff.rfl,Iff.rfl,le_antisymm_iff.symm⟩

theorem gauge_release (A : Axes E) (M : Masses) (hh : 0 < h) (hs : s ∈ lineSet) :
    (∃! X : Domain E M h, firstMap X = s) ↔ h * gauge A M s < 1 := by
  rw [← (gauge_range A M hh hs).1]
  constructor
  · exact fun hg => hg.exists
  rintro ⟨X,hX⟩
  exact ⟨X,hX,fun _ hy => firstMap_injective M h (hy.trans hX.symm)⟩

lemma realized_line (A : Axes E) (M : Masses) (hh : 0 < h) (hs : s ∈ closure (possible E M h)) :
    s ∈ lineSet := by
  rw [← finishes A M hh] at hs
  obtain ⟨x,rfl⟩ := hs
  exact final_line x

theorem shrink_limit (A : Axes E) (hh : 0 < h) (hs : s ∈ closure (possible E M h))
    (hr : r ∈ Ico (0:ℝ) 1) : ∃! X : Domain E M h, firstMap X = r • s := by
  have hl := realized_line A M hh hs
  have hg := (gauge_range A M hh hl).2.1.mp hs
  rw [gauge_release A M hh (line_scaled hl hr.1),gauge_scale A M hl hr.1,mul_left_comm]
  exact (mul_le_of_le_one_right hr.1 hg).trans_lt hr.2

theorem star (A : Axes E) (M : Masses) (hh : 0 < h) :
    StarConvex ℝ (0 : Triple) (possible E M h) := by
  intro s hs a b ha hb he
  rw [smul_zero,zero_add]
  rcases (show b ≤ 1 by linarith only [he,ha]).eq_or_lt with hi|hi
  · simpa only [hi,one_smul]
  exact (shrink_limit A hh (subset_closure hs) ⟨hb,hi⟩).exists

theorem attainable_energy (A : Axes E) (M : Masses) (hq : lineup Q) (hh : 0 < h) :
    (∃ T, ticket M Q T (-h)) ↔ h * gauge A M (distances Q) < 1 := by
  rw [← (gauge_range A M hh (line_mem hq)).1]
  constructor
  · rintro ⟨T,q,v,H,hf,h₀⟩
    have H' : FirstContact M T q v := ⟨H,hf.symm ▸ hq⟩
    obtain ⟨X,he⟩ := motion_entry A H' (neg_inj.mp h₀)
    exact ⟨X,(congrArg (fun x => x.2.2) he).trans (congrArg distances hf)⟩
  rintro ⟨X,hX⟩
  obtain ⟨T,q,v,H,he,_,hd⟩ := (firstMap_iff X _).mp hX
  obtain ⟨R,a,ha⟩ := (distances_eq.mp hd).placement
  exact ⟨T,_,_,(H.place R a).toContact,ha,
    by rw [(place_distances R a _).binding M,he]⟩

end Edge

end ThreeBody.Release
