module

public import ThreeBody.SpaceFlyoutReduceTest

/-! # Exact rational row witnesses for separate kernel checks -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
/-- The order and every signed rational coefficient are part of a witness. -/
def term (a b c d : ℕ) (e : ℤ) (k i : ℕ) (n : ℤ) (m : ℕ) : Term :=
  ⟨⟨a,b,c,d,e,k,i == 1⟩,(n:ℚ)/m⟩

def entry (n : ℕ) (ts : List Term) : Band := ⟨n,⟨ts⟩⟩
def tile (n : ℤ) (m : ℕ) (ts : List Band) : Jet := ⟨⟨ts⟩,(n:ℚ)/m⟩

def equalList {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a::xs, b::ys => f a b && equalList f xs ys
  | _, _ => false

lemma equalList_ok {α : Type} {f : α → α → Bool}
    (hf : ∀ {x y}, f x y = true → x = y)
    {xs ys : List α} (h : equalList f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [equalList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equalList] at h
    | cons y ys =>
      rw [equalList,Bool.and_eq_true] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

def equalTerm (a b : Term) := a.mode == b.mode && a.coeff == b.coeff
def equalBand (a b : Band) := a.order == b.order && equalList equalTerm a.row.data b.row.data
def equal (a b : Jet) := equalList equalBand a.series.data b.series.data && a.error == b.error

lemma equalTerm_ok {a b : Term} (h : equalTerm a b = true) : a = b := by
  rw [equalTerm,Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  exact congrArg₂ Term.mk h.1 h.2

lemma equalBand_ok {a b : Band} (h : equalBand a b = true) : a = b := by
  rw [equalBand,Bool.and_eq_true,beq_iff_eq] at h
  exact congrArg₂ Band.mk h.1 (congrArg Row.mk (equalList_ok equalTerm_ok h.2))

theorem exact_tile {a b : Jet} (h : equal a b = true) : a = b := by
  rw [equal,Bool.and_eq_true,beq_iff_eq] at h
  exact congrArg₂ Jet.mk (congrArg Series.mk (equalList_ok equalBand_ok h.1)) h.2

end Tidal.Shooting.Reduce

end ThreeBody.Space
