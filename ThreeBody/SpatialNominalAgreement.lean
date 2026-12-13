module

public import ThreeBody.SpatialNominalFit

/-! # From Newton's equations to all fourteen nominal predictions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

variable {F : ℝ → Triple3} {D : Set ℝ} {gs : List Panel} {b : Box}

open Enclosures.TestFlight (problem)

lemma report_at (i : Fin 7) : list.get i = proposed i :=
  List.get_ofFn proposed i

theorem enumeration (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : test gs = some b) : ∃ τ : Fin 7 → ℝ, Enumeration F 0 12 list τ := by
  obtain ⟨ht,he⟩ := accepted hc
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) D F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have hs := exact_count hf
    (show verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some b from ht) he
  push_cast at hs
  exact hs

structure Agreement (F : ℝ → Triple3) (τ : Fin 7 → ℝ) : Prop where
  order : StrictMono τ
  exact_iff : ∀ i t, Encounter F i t ↔ ∃ j, (proposed j).label = i ∧ τ j = t
  labels : ∀ j, pairNumber (proposed j).label = (Seven.data j).pair
  estimates : Tight F τ
  fits : Seven.Within (1/2) τ (readings F τ)
  reports : ∀ j, Seven.Agrees (Seven.data j).time (τ j) ∧
    Seven.Agrees (Seven.data j).distance (readings F τ j)
  closest : ∀ i, i ≠ 4 → readings F τ 4 < readings F τ i

theorem matching {τ : Fin 7 → ℝ} (he : Enumeration F 0 12 list τ) : Agreement F τ := by
  have h : Tight F τ := tight fun i => by rw [← report_at]; exact he.bounds i
  have hh := h.within
  refine ⟨he.strict,?_,fun j => (matches_table j).1,h,hh,Seven.nominal hh,
    (Seven.table (by norm_num) hh).2.2⟩
  intro i t
  simp_rw [← report_at]
  exact he.exact_iff i t

/-- Every qualifying local minimum of the physical motion is counted,
and all 14 predictions agree with the actual times and distances. -/
theorem predictions (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) D F)
    (hc : test gs = some b) : ∃ τ, Agreement F τ := by
  obtain ⟨τ,hτ⟩ := enumeration H hc
  exact ⟨τ,matching hτ⟩

end Newton.Nominal

end ThreeBody.Space
