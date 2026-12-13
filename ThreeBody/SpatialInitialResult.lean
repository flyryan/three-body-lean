module

public import ThreeBody.SpatialInitialCheck

/-! # Exact numeric first-step forecast for the original positions and velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.FirstStep
open Enclosures.TestFlight (problem)
open Search (Positions realize)

def Q : Positions :=
  (![9995201/10000000,1199119/400000,1/10000],
   ![-718870427/360000000,-6247/6250,-1/5000],![449/450,-3197/3200,1/10000])

def V : Positions :=
  (![-9599/1000000,-881/20000,1/1000],
   ![2259173/36000000,6/625,-1/500],![-2/45,3/160,1/1000])

def box := step.after (origin (problem 1))

lemma report : box.q = Q ∧ box.v = V := by decide +kernel

lemma ready : verify (problem 1) (1/10) (29/10) (1/3000) (1/400) [step] = some box := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp checked
  unfold test at hb
  have hw := (verified hb).ok
  unfold evaluate at hw
  have hd := (walk_cons hw).2
  rw [walk,Option.some.injEq] at hd
  rwa [← hd] at hb

/-- The input, output fractions and analytic conclusion carry no file
or numerical assumption. The clearance is continuous in time. -/
theorem from_start :
    ∃! F, MaximalFlight Seven.masses Seven.initial (Seven.velocities 1) univ F ∧
      (∀ t ∈ Icc (0:ℝ) (1/10), Apart (F t) (29/10)) ∧
      ‖F (1/10) - realize Q‖ < 1/3000 ∧ ‖deriv F (1/10) - realize V‖ < 1/400 := by
  obtain ⟨f,_,H,_⟩ := Enclosures.TestFlight.at_twelve
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ f :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using H)
  have he := verify_ok hf ready
  unfold Forecast at he
  rw [report.1,report.2] at he
  push_cast at he
  refine ⟨f,⟨H,fun t ht => (he.1 t (Icc_subset_uIcc ht)).2,he.2⟩,?_⟩
  intro g hg
  exact funext (fun t => (hg.1.unique H).2 (mem_univ t))

end Newton.FirstStep

end ThreeBody.Space
