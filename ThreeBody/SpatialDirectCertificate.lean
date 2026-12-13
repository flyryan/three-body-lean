module

public import ThreeBody.SpatialDirectProgram

/-! # Correctness and termination for one position request -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

open Search

variable {r : Request} {M : Masses} {X V : Triple3} {i : Choices} {T : ℝ}
  {ε : ℚ} {p : Packet} {d : ℕ} {D : Set ℝ} {f : ℝ → Triple3}

namespace RepresentsFlight

variable (h : RepresentsFlight r M X V i T) (H : MaximalFlight M X V D f)
include h H

theorem physical (ha : p.AccurateFor M (expansion M X V i) T)
    (ho : p.verify ε = some p.output) :
    T ∈ D ∧ ‖f T - restoreAt M X V T (realize p.output)‖ < (ε:ℝ) := by
  obtain ⟨g,F⟩ := h.chart.formula M V
  obtain ⟨ht,he⟩ := F.packet ho ha
  have heq := H.unique F.maximal
  have ht' : T ∈ D := heq.1.symm ▸ ht
  refine ⟨ht',?_⟩
  rw [heq.2 ht']
  exact he

theorem bounded (ho : r.upTo ε d = some p) :
    p.AccurateFor M (expansion M X V i) T ∧ p.verify ε = some p.output ∧
      T ∈ D ∧ ‖f T - restoreAt M X V T (realize p.output)‖ < (ε:ℝ) := by
  obtain ⟨ha,hv⟩ := tryUpTo_spec h.weights (h.rows Circuit.prepared) ho
  exact ⟨ha,hv,h.physical H ha hv⟩

theorem stops (hε : 0 < ε) :
    T ∈ D ↔ ∃ p, ∀ᶠ d in atTop, r.upTo ε d = some p := by
  obtain ⟨_,F⟩ := h.chart.formula M V
  rw [(H.unique F.maximal).1]
  simp only [Request.upTo,tryUpTo_eq _ (h.rows Circuit.prepared)]
  exact F.finite_iff (h.rows Circuit.prepared).accurate hε r.weights

theorem halts (hε : 0 < ε) : r.Succeeds ε ↔ T ∈ D := by
  obtain ⟨_,F⟩ := h.chart.formula M V
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨hp,hv⟩ := tryLevel_spec h.weights (h.rows Circuit.prepared) ha
    exact (h.physical H hp hv).1
  rw [(H.unique F.maximal).1]
  rintro ⟨u,hu,ht⟩
  exact willHit _ (h.rows Circuit.prepared) F.disk hε ⟨u,abs_lt.mpr hu,ht⟩

theorem answer (hs : r.Succeeds ε) :
    let p := r.answer ε hs
    p.AccurateFor M (expansion M X V i) T ∧ p.verify ε = some p.output ∧
      T ∈ D ∧ ‖f T - restoreAt M X V T (realize p.output)‖ < (ε:ℝ) := by
  obtain ⟨ha,hv⟩ := tryLevel_spec h.weights (h.rows Circuit.prepared) (Request.answer_spec hs)
  exact ⟨ha,hv,h.physical H ha hv⟩

end RepresentsFlight

end ThreeBody.Space.Enclosures
