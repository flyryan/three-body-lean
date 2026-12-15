module

public import ThreeBody.SpaceFlyoutReduceColors

/-! # Inductive certificates for a partitioned zero identity -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {q : Ledger} {n : ℕ}

def erased (q : Ledger) (n : ℕ) : Bool :=
  cancel (Jet.pure (region (fun j => n == j) q))

def exhausted (q : Ledger) (n : ℕ) : Bool :=
  (region (fun j => decide (n ≤ j)) q).data.isEmpty

def Clean (q : Ledger) (n : ℕ) : Prop :=
  ∀ x, (region (fun j => decide (n ≤ j)) q).val x = 0

theorem cleared (h : exhausted q n = true) : Clean q n := by
  intro x
  rw [Series.val,List.isEmpty_iff.mp h];rfl

theorem lower (h : erased q n = true) (hs : Clean q (n+1)) : Clean q n := by
  intro x
  rw [split_values,hs,add_zero,←Series.trim_val,Series.val]
  rw [erased,cancel,trim_eq,Jet.pure] at h
  rw [List.isEmpty_iff.mp h];rfl

theorem total_zero (h : Clean q 0) (x : State) : (body q).val x = 0 := by
  rw [←all_values]
  simpa using h x

theorem body_sound {a : Jet} {e : ℚ}
    (h : equal a ⟨body q,e⟩ = true) : a = ⟨body q,e⟩ := exact_tile h

end Tidal.Shooting.Reduce

end ThreeBody.Space
