module

public import Ledger.Partition

/-! # Checking a harmonic polynomial by parts

The polynomial can be chosen arbitrarily. A subdivision only controls the
amount of arithmetic at one time. Each node carries the proof that it still
represents the same function and accounts for its derivative.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Space
open Tidal.Shooting.Wave Tidal.Shooting.Wave.Sparse Tidal.Shooting.Wave.Numerical
namespace Tidal.Shooting.Reduce
namespace Plan

structure Piece (C : Config) (v : Rates) where
  part : Parcel
  value : Series
  good : part.Good C v
  agrees : View part.dense value

variable {C : Config} {v : Rates}

/-- Degree n+2, starting at offset k in the list of terms. -/
def row (P : Series) (n k w : ℕ) : Series :=
  Series.term (n+2) ⟨((Propose.find P (n+2)).data.drop k).take w⟩

def piece (C : Config) (v : Rates) (P : Series) (n k w : ℕ) (c : Schedule) :
    Piece C v :=
  let U := row P n k w
  ⟨make C v U c,condense U,certified C v U c (by
    simp only [U,row,Series.above,Series.term,List.all_cons,List.all_nil,
      Bool.and_true,decide_eq_true_eq]
    omega),View.self _⟩

def join (p q : Piece C v) : Piece C v :=
  ⟨link p.part q.part,p.value+q.value,link_good p.good q.good,p.agrees.join q.agrees⟩

def reduce (p : Piece C v) : Piece C v :=
  ⟨p.part,trim p.value,p.good,normalize p.agrees⟩

/-- A finite cancellation check with a cut after the first n groups. -/
def zero (l : Ledger) (n : ℕ) : Bool :=
  (List.range n).all (erased l) && exhausted l n

lemma clean {l : Ledger} {n : ℕ} (h : zero l n = true) : Clean l 0 := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have all := List.all_eq_true.mp a
  have descend : ∀ k ≤ n, Clean l k := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact cleared b
    | of_succ k h ih => exact lower (all _ (List.mem_range.mpr h)) ih
  exact descend 0 (Nat.zero_le _)

private lemma reflexive {α : Type} {f : α → α → Bool} (hf : ∀ x, f x x = true)
    (a : List α) : equalList f a a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih => rw [equalList,hf,ih];rfl

lemma same (a : Jet) : equal a a = true := by
  simp only [equal,beq_self_eq_true,Bool.and_true]
  apply reflexive
  intro b
  simp only [equalBand,beq_self_eq_true,Bool.true_and]
  exact reflexive (fun t => by simp [equalTerm]) _

def force (v : Rates) (cuts : Schedule) := lay cuts v.force.series.data

def accepts (p : Piece C v) (cuts : Schedule) (n : ℕ) (d : ℚ) : Bool :=
  let e := v.force.error + p.part.cost
  decide (0 ≤ e) && decide (tailCost C e ≤ d) &&
    zero (force v cuts ++ p.part.book) n

theorem bound {p : Piece C v} {cuts : Schedule} {n : ℕ} {d : ℚ}
    (hv : Ready C v) (ho : 0 < C.order)
    (h : accepts p cuts n d = true) : Priced C ⟨p.value,d⟩ := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨he,hd⟩,hz⟩ := h
  have hf : equal v.force ⟨body (force v cuts),v.force.error⟩ = true := by
    rw [force,exact_rows]
    exact same _
  intro speed k hs ha hk
  exact quoted (from_books hv p.good hf (clean hz) ho he hd) p.agrees hs ha hk

end Plan
end Tidal.Shooting.Reduce
end ThreeBody.Space
