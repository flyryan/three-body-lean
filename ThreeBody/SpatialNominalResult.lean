module

public import ThreeBody.SpatialNominalWindows
public import ThreeBody.SpaceNewtonEventResult

/-! # One test certifies the original flight, seven visits and the table at nominal input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Nominal

open Enclosures.TestFlight (problem)
variable {F : ℝ → Triple3} {gs : List Panel} {b : Box}

/-- Physical conclusions, with one common set of times for all checks. -/
structure Result (F : ℝ → Triple3) (b : Box) : Prop extends SevenResult F b where
  readings_ok : ∃ τ : Fin 7 → ℝ, Episodes F 0 12 records τ ∧ Closest F .bc (τ 4) ∧
    Agreement F τ ∧ ∀ i, (proposed i).Contains F (τ i)

theorem result (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F)
    (hc : complete gs = some b) : Result F b := by
  obtain ⟨hs,ht⟩ := complete_ok hc
  obtain ⟨τ,he⟩ := enumeration H ht
  have hv := (accepted ht).1
  obtain ⟨hd,hx,hu⟩ := twelve_ok H hv
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have hm : verify (problem 1) 12 (841/100000) (6/10^24) (4/10^23) gs = some b := hv
  have hj : Enumeration F 0 ((12:ℚ):ℝ) records τ := by simpa using coarse he
  have hepi := (windows hf hm hj hs).episodes
  push_cast at hepi
  have ha := fun j => verify_gate hf hm ((of_decide_eq_true hs).2.2.1 j)
  have hl : Safe F 0 := by
    have hh := ha (0 : Fin 8)
    change Safe F ((0:ℚ):ℝ) at hh
    rwa [Rat.cast_zero] at hh
  have hr : Safe F 12 := by
    have hh := ha (7 : Fin 8)
    change Safe F ((12:ℚ):ℝ) at hh
    simpa using hh
  have hbest := closest hepi hl hr
  exact ⟨⟨H,fun t t' => (hd t t').2,hx,hu,⟨τ,hepi,hbest⟩,hepi.card⟩,
    τ,hepi,hbest,matching he,fun i => by rw [← report_at]; exact he.bounds i⟩

/-- The sole hypothesis tests the supplied polynomials. -/
theorem from_start (hc : complete gs = some b) : ∃! F, Result F b := by
  obtain ⟨f,_,H,_⟩ := Enclosures.TestFlight.at_twelve
  refine ⟨f,result H hc,fun g hg => ?_⟩
  exact funext (fun t => (hg.flight.unique H).2 (mem_univ t))

end Newton.Nominal

end ThreeBody.Space
