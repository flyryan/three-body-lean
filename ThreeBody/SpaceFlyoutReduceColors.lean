module

public import ThreeBody.SpaceFlyoutReduceDegree

/-! # Separating a sparse residual into independently checked sums -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
/-- A band with an arbitrary partition of its monomials. The labels need
not be unique, ordered or even consistent across two different bands. -/
structure Stripe where
  index : ℕ
  blocks : List (ℕ × Row)

abbrev Ledger := List Stripe

def flatten (P : Stripe) : Band :=
  ⟨P.index, ⟨P.blocks.flatMap (fun t => t.2.data)⟩⟩

def detail (labels : ℕ → Bool) (P : Stripe) : List Band :=
  (P.blocks.filter (fun t => labels t.1)).map (fun t => ⟨P.index,t.2⟩)

def region (labels : ℕ → Bool) (q : Ledger) : Series :=
  ⟨q.flatMap (detail labels)⟩
def body (q : Ledger) : Series := ⟨q.map flatten⟩

lemma body_append (q r : Ledger) : body (q++r) = body q+body r := by
  simp only [body,List.map_append]; rfl

variable {x : State}

lemma all_values (q : Ledger) : (region (fun _ => true) q).val x = (body q).val x := by
  simp only [region,Series.val,body]
  induction q with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons,Series.append,List.map_cons,Series.cons,ih]
    congr 1
    clear ih t
    obtain ⟨n,b⟩ := a
    induction b with
    | nil => simp [detail,flatten,Series.total,Band.val,Row.val,Row.total]
    | cons p ps ih =>
      simp only [detail,flatten,List.filter_cons,↓reduceIte,List.map_cons,List.flatMap_cons,
        Series.cons] at ih ⊢
      rw [ih]
      simp [Band.val,Row.val,Row.total,mul_add]

lemma split_values (q : Ledger) (n : ℕ) :
    (region (fun j => decide (n ≤ j)) q).val x =
      (region (fun j => n == j) q).val x + (region (fun j => decide (n+1 ≤ j)) q).val x := by
  simp only [region,Series.val]
  induction q with
  | nil => simp [Series.total]
  | cons a t ih =>
    simp only [List.flatMap_cons,Series.append]
    rw [ih,add_add_add_comm (Series.total x (detail (fun j => n == j) a))]
    congr 1
    clear ih t
    obtain ⟨m,b⟩ := a
    induction b with
    | nil => simp [detail,Series.total]
    | cons p ps ih =>
      rcases lt_trichotomy n p.1 with h|h|h
      · simp only [detail,List.filter_cons,decide_eq_true h.le,show (n == p.1)=false from
          beq_eq_false_iff_ne.mpr h.ne,decide_eq_true (show n+1 ≤ p.1 from h),↓reduceIte,Bool.false_eq_true,
          List.map_cons,Series.cons] at ih ⊢
        rw [ih,add_left_comm]
      · simp only [detail,List.filter_cons,decide_eq_true h.le,beq_iff_eq.mpr h,
          decide_eq_false (show ¬n+1≤p.1 by omega),↓reduceIte,Bool.false_eq_true,
          List.map_cons,Series.cons] at ih ⊢
        rw [ih,add_assoc]
      · simp only [detail,List.filter_cons,decide_eq_false h.not_ge,show (n == p.1)=false from
          beq_eq_false_iff_ne.mpr h.ne',decide_eq_false (show ¬n+1≤p.1 by omega),↓reduceIte,
          Bool.false_eq_true] at ih ⊢
        exact ih

end Tidal.Shooting.Reduce

end ThreeBody.Space
