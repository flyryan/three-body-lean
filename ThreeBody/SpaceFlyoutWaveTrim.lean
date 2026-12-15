module

public import ThreeBody.SpaceFlyoutWaveBand

/-! # Canceling coefficients separately at each distance order -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Series
def merge (ts : List Band) (a : Band) : List Band :=
  match ts with
  | [] => [a]
  | t::tail =>
    if t.order == a.order then ⟨a.order,a.row+t.row⟩::tail else a::ts

def discard (a : Band) : Option Band :=
  let v := a.collect
  if v.row.data.isEmpty then none else some v

def trim (P : Series) : Series :=
  let ts := P.data.mergeSort (fun a c => a.order ≤ c.order)
  ⟨(ts.foldl merge []).filterMap discard⟩

lemma merged (ts : List Band) (a : Band) :
    total x (merge ts a) = total x ts + a.val x := by
  cases ts with
  | nil => rw [merge,cons];simp [total]
  | cons t ts =>
    rw [merge]
    split
    next he =>
      have hm : t.order = a.order := by simpa using he
      rw [cons,cons]
      simp only [Band.val,Row.add_val,hm]
      ring
    rw [cons,add_comm]

lemma folded (ts us : List Band) :
    total x (ts.foldl merge us) = total x us + total x ts := by
  induction ts generalizing us with
  | nil => simp [total]
  | cons t ts ih => rw [List.foldl_cons,ih,merged,cons,add_assoc]

lemma discards (ts : List Band) : total x (ts.filterMap discard) = total x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.filterMap_cons,cons,discard]
    by_cases h : t.collect.row.data.isEmpty = true
    · rw [ite_eq_left h]
      have h0 : t.val x = 0 := by
        rw [←t.collect_val,Band.val,Row.val,List.isEmpty_iff.mp h];simp [Row.total]
      rw [h0,zero_add];exact ih
    rw [ite_eq_right h]
    change total x (t.collect::_) = _
    rw [cons,Band.collect_val,ih]

lemma trim_val (P : Series) : P.trim.val x = P.val x := by
  have hp := (List.mergeSort_perm P.data (fun a c => a.order ≤ c.order)).map (fun t => t.val x)
  simp only [val,trim,discards,folded,show total x [] = 0 from rfl,zero_add]
  exact hp.sum_eq

def above (P : Series) (n : ℕ) := P.data.all (fun a => n ≤ a.order)

lemma major {u : Speed} (h : Region x p b) (hu : u.Allows p) (P : Series)
    (ha : ∀ a ∈ P.data, N ≤ a.order) : ‖P.val x‖ ≤ (P.weight u:ℝ)*b^N := by
  rw [val,weight]
  revert ha
  induction P.data with
  | nil => simp [total]
  | cons a as ih =>
    intro ha
    rw [cons,List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (a.above h hu (ha a (by simp))) ?_)
    exact ih (fun v h => ha v (List.mem_cons_of_mem _ h))

lemma quick {u : Speed} (h : Region x p b) (hu : u.Allows p) (P : Series) :
    ‖P.val x‖ ≤ (P.weight u:ℝ) := by
  simpa using major (N:=0) h hu P (fun _ _ => Nat.zero_le _)

lemma small {u : Speed} (h : Region x p b) (hu : u.Allows p) {P : Series}
    (hm : P.above 1 = true) : ‖P.val x‖ ≤ (P.weight u:ℝ)*b := by
  have ha : ∀ a ∈ P.data, 1 ≤ a.order := by simpa [above,List.all_eq_true] using hm
  simpa only [pow_one] using major h hu P ha

end Series

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
