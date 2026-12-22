module

public import ThreeBody.SpaceFlyoutReduceDigest

/-! # A harmonic certificate contains each coefficient only once

A block label decides where to check cancellation. Its width only decides
how to slice a list. Even a bad width leaves the concatenation unchanged.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Space
open Tidal.Shooting.Wave Tidal.Shooting.Wave.Sparse Tidal.Shooting.Wave.Numerical
namespace Tidal.Shooting.Reduce
namespace Plan

abbrev Cuts := List (ℕ × ℕ)
abbrev Schedule := List Cuts

/-- Send any unassigned tail to block zero. -/
def split : Cuts → List Term → List (ℕ × Row)
  | [], [] => []
  | [], t::ts => [(0,⟨t::ts⟩)]
  | (i,n)::cs, ts => (i,⟨ts.take n⟩) :: split cs (ts.drop n)

lemma join_split (c : Cuts) (ts : List Term) :
    (split c ts).flatMap (fun t => t.2.data) = ts := by
  induction c generalizing ts with
  | nil => cases ts <;> simp [split]
  | cons v c ih =>
    rcases v with ⟨i,n⟩
    rw [split,List.flatMap_cons,ih]
    exact List.take_append_drop _ _

def sizes (s : List (ℕ × Row)) : Cuts := s.map fun t => (t.1,t.2.data.length)

lemma split_join (s : List (ℕ × Row)) :
    split (sizes s) (s.flatMap fun t => t.2.data) = s := by
  induction s with
  | nil => rfl
  | cons v vs ih =>
    rcases v with ⟨i,⟨ts⟩⟩
    simp only [sizes,List.map_cons,List.flatMap_cons,split,List.take_left,List.drop_left]
    exact congrArg (List.cons (i,⟨ts⟩)) ih

def lay (c : Schedule) : List Band → Ledger
  | [] => []
  | b::bs => ⟨b.order,split (c.headD []) b.row.data⟩ :: lay c.tail bs

theorem exact_rows (c : Schedule) (P : Series) : body (lay c P.data) = P := by
  rcases P with ⟨bs⟩
  change Series.mk (List.map flatten (lay c bs)) = _
  congr 1
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    rw [lay,List.map_cons,ih]
    simp only [flatten,join_split]

def schedule (l : Ledger) : Schedule := l.map fun b => sizes b.blocks

theorem exact_ledger (l : Ledger) : lay (schedule l) (body l).data = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rcases b with ⟨n,s⟩
    change lay (sizes s :: schedule l) (flatten ⟨n,s⟩ :: (body l).data) = _
    rw [lay]
    exact congr (congrArg List.cons (congrArg (Stripe.mk n) (split_join s))) ih

/-- The input polynomial and a schedule specify the entire parcel. -/
def make (C : Config) (v : Rates) (P : Series) (c : Schedule) : Parcel :=
  let s := subtotal C v P
  ⟨P,condense P,lay c s.series.data,s.error⟩

lemma evaluation (C : Config) (v : Rates) (P : Series) (c : Schedule) :
    (make C v P c).eval = subtotal C v P := by
  simp only [make,Parcel.eval,exact_rows]

theorem certified (C : Config) (v : Rates) (P : Series) (c : Schedule)
    (hp : P.above 1 = true) : (make C v P c).Good C v := by
  refine ⟨hp,rfl,?_⟩
  intro x p b hx hs hv
  rw [evaluation]
  exact subtotal_ok hx hs hv _

/-- Given the equalities already used to check each original record,
recover it exactly, including order, labels and error. -/
theorem recover {a : Parcel} {C : Config} {v : Rates}
    (hd : condense a.poly = a.dense) (hs : subtotal C v a.poly = a.eval) :
    make C v a.poly (schedule a.book) = a := by
  simp only [make,hs,hd,Parcel.eval,exact_ledger]

/-- An intermediate sum needs no separate list of coefficients. -/
theorem normalize {P Q : Series} (h : View P Q) : View P (trim Q) := by
  intro x
  rw [trim_eq,Series.trim_val,h x]

end Plan
end Tidal.Shooting.Reduce
end ThreeBody.Space
