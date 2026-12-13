module

public import ThreeBody.SpaceNewtonEventCensus

/-! # Counting both pairs with times and distinct timestamps -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {τ : Fin ms.length → ℝ}

/-- All qualifying local minima in the open interval, indexed by pair
and physical time. This set does not mention the proposed reports. -/
def Turns (F : ℝ → Triple3) (s e : ℝ) : Set (Pair × ℝ) :=
  {u | u.2 ∈ Ioo s e ∧ Visit F u.1 u.2}

theorem turns_eq (h : Enumeration F s e ms τ) :
    Turns F s e = Set.range (fun j => ((ms.get j).label, τ j)) := by
  ext ⟨p,t⟩
  rw [Turns,mem_ofPred_eq,h.exact_iff]
  simp only [mem_range,Prod.mk.injEq]

theorem turns_card (h : Enumeration F s e ms τ) : (Turns F s e).ncard = ms.length := by
  have hi : Function.Injective (fun j => ((ms.get j).label, τ j)) :=
    fun _ _ eq => h.strict.injective (congrArg Prod.snd eq)
  rw [turns_eq h,Set.ncard_range_of_injective hi]
  simp

theorem turns_times (h : Enumeration F s e ms τ) :
    (Prod.snd '' Turns F s e).ncard = ms.length := by
  have eq : Prod.snd '' Turns F s e = Set.range τ := by
    rw [turns_eq h,← Set.range_comp]
    rfl
  rw [eq,Set.ncard_range_of_injective h.strict.injective]
  simp

end Newton.Extended

end ThreeBody.Space
