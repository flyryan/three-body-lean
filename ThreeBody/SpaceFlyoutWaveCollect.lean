module

public import ThreeBody.SpaceFlyoutWaveRow

/-! # Collecting like terms with no dependence on order correctness -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Row

/-- A total ordering is useful for speed and completeness. Soundness only
uses permutation invariance and an exact test of the mode at each merge. -/
def before (a c : Term) : Bool := compare a.mode c.mode != .gt
def insert (ts : List Term) (a : Term) : List Term :=
  if a.coeff == 0 then ts else
  match ts with
  | [] => [a]
  | t::tail =>
    if t.mode == a.mode then
      let c := t.coeff + a.coeff
      if c == 0 then tail else ⟨a.mode,c⟩::tail
    else a::ts

def collect (r : Row) : Row := ⟨(r.data.mergeSort before).foldl insert []⟩

lemma insert_total (ts : List Term) (a : Term) :
    total x (insert ts a) = total x ts + a.val x := by
  rw [insert.eq_def]
  split
  next hc => rw [Term.val,show a.coeff = 0 by simpa using hc];simp
  cases ts with
  | nil => rw [total_cons];simp [total]
  | cons t ts =>
    dsimp only
    split
    next he =>
      have hm : t.mode = a.mode := by simpa using he
      split
      next hz =>
        have he : t.coeff + a.coeff = 0 := by simpa using hz
        have hc := congrArg (Rat.cast (K:=ℂ)) he
        rw [Rat.cast_add,Rat.cast_zero] at hc
        rw [total_cons,Term.val,Term.val,hm]
        linear_combination -a.mode.val x * hc
      rw [total_cons,total_cons,Term.val,Term.val,Term.val,hm]
      dsimp only
      push_cast
      ring
    rw [total_cons,add_comm]

lemma fold_total (ts us : List Term) :
    total x (ts.foldl insert us) = total x us + total x ts := by
  induction ts generalizing us with
  | nil => simp [total]
  | cons t ts ih => rw [List.foldl_cons,ih,insert_total,total_cons,add_assoc]

lemma collect_val (r : Row) : r.collect.val x = r.val x := by
  have hp := (List.mergeSort_perm r.data before).map (fun t => t.val x)
  rw [val,collect]
  change total x ((r.data.mergeSort before).foldl insert []) = _
  rw [fold_total,show total x [] = 0 from rfl,zero_add]
  exact hp.sum_eq

def clears (r : Row) : Bool := r.collect.data.isEmpty

lemma clears_sound {r : Row} (h : r.clears = true) : r.val x = 0 := by
  have he := List.isEmpty_iff.mp h
  rw [←collect_val,val,he]
  rfl

end Row

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
