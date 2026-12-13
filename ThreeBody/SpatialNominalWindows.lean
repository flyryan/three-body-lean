module

public import ThreeBody.SpatialNominalAgreement
public import ThreeBody.SpaceNewtonEventBoth

/-! # The narrow intervals also certify the reported physical windows -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

variable {F : ℝ → Triple3} {gs : List Panel} {b : Box} {τ : Fin 7 → ℝ}

def complete (gs : List Panel) : Option Box :=
  if splits records stops 12 gs then test gs else none

lemma complete_ok (hc : complete gs = some b) :
    splits records stops 12 gs = true ∧ test gs = some b := by
  unfold complete at hc
  split at hc
  · exact ⟨by assumption,hc⟩
  contradiction

set_option maxHeartbeats 1500000 in
theorem nested : ∀ i : Fin 7,
    (records.get i).label = (proposed i).label ∧
    (records.get i).left ≤ (proposed i).left ∧ (proposed i).right ≤ (records.get i).right ∧
    (records.get i).lower ≤ (proposed i).lower ∧ (proposed i).upper ≤ (records.get i).upper := by
  decide +kernel

lemma in_record (i : Fin 7) {t : ℝ} (hh : (proposed i).Contains F t) :
    (records.get i).Contains F t := by
  obtain ⟨hl,ha,hb,hc,hd⟩ := nested i
  unfold Report.Contains
  rw [hl]
  have le {x y : ℚ} (h : x ≤ y) := (Rat.cast_le (K := ℝ)).mpr h
  exact ⟨⟨(le ha).trans_lt hh.1.1,hh.1.2.trans_le (le hb)⟩,
    ⟨(le hc).trans_lt hh.2.1,hh.2.2.trans_le (le hd)⟩⟩

theorem coarse (he : Enumeration F 0 12 list τ) : Enumeration F 0 12 records τ := by
  have hb (i : Fin 7) : (proposed i).Contains F (τ i) := by
    rw [← report_at]
    exact he.bounds i
  refine ⟨he.strict,fun i => in_record i (hb i),?_⟩
  intro p t
  rw [he.exact_iff]
  have hk (i : Fin 7) : (list.get i).label = (records.get i).label := by
    rw [report_at,(nested i).1]
  exact exists_congr fun i => and_congr (iff_of_eq (congrArg (fun v => v = p) (hk i))) Iff.rfl

end Newton.Nominal

end ThreeBody.Space
