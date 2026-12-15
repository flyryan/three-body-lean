module

public import ThreeBody.SpaceFlyoutWavePower

/-! # Finite complex sums and products over signed and unsigned modes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
structure Row where
  data : List Term
  deriving Inhabited, Repr

namespace Row
def atom (m : Mode) : Row := ⟨[⟨m,1⟩]⟩
def number (c : ℚ) : Row := ⟨[⟨{},c⟩]⟩
def bar (r : Row) : Row := ⟨r.data.map Term.bar⟩
def scale (c : ℚ) (r : Row) : Row := ⟨r.data.map (·.scale c)⟩

instance : Zero Row := ⟨⟨[]⟩⟩
instance : One Row := ⟨number 1⟩
instance : Add Row := ⟨fun r t => ⟨r.data ++ t.data⟩⟩
instance : Neg Row := ⟨fun r => ⟨r.data.map Term.opposite⟩⟩
instance : Sub Row := ⟨fun r t => r + -t⟩
instance : Mul Row := ⟨fun r t => ⟨r.data.flatMap fun m => t.data.map (m.times ·)⟩⟩

noncomputable def total (x : State) (ts : List Term) : ℂ :=
  (ts.map (fun t => t.val x)).sum
noncomputable def val (r : Row) (x : State) := total x r.data

lemma total_cons (t : Term) (ts : List Term) : total x (t::ts) = t.val x + total x ts := rfl
lemma total_append (ts us : List Term) : total x (ts++us) = total x ts + total x us := by
  simp [total]

lemma atom_val (m : Mode) : (atom m).val x = m.val x := by simp [val,atom,total,Term.val]
lemma number_val (c : ℚ) : (number c).val x = (c:ℂ) := by
  simp [val,number,total,Term.val,Mode.blank]
lemma zero_val : (0 : Row).val x = 0 := rfl
lemma one_val : (1 : Row).val x = 1 := by
  change (number 1).val x = 1
  simp [number_val]

lemma add_val (r t : Row) : (r+t).val x = r.val x + t.val x := total_append _ _
lemma neg_val (r : Row) : (-r).val x = -r.val x := by
  change total x (r.data.map Term.opposite) = -total x r.data
  induction r.data with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,total_cons,Term.opposite_val,ih,total_cons];ring
lemma sub_val (r t : Row) : (r-t).val x = r.val x - t.val x := by
  change (r + -t).val x = _
  rw [add_val,neg_val,sub_eq_add_neg]

lemma bar_val (r : Row) : r.bar.val x = conj (r.val x) := by
  change total x (r.data.map Term.bar) = conj (total x r.data)
  induction r.data with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,total_cons,Term.bar_val,ih,total_cons,map_add]

lemma scale_val (c : ℚ) (r : Row) : (scale c r).val x = c*r.val x := by
  change total x (r.data.map (·.scale c)) = c*total x r.data
  induction r.data with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,total_cons,Term.scale_val,ih,total_cons,mul_add]

lemma total_times (hs : 0 < x.S) (a : Term) (ts : List Term) :
    total x (ts.map (a.times ·)) = a.val x*total x ts := by
  induction ts with
  | nil => simp [total]
  | cons m ms ih => rw [List.map_cons,total_cons,Term.times_val _ _ hs,ih,total_cons,mul_add]

lemma mul_val (hs : 0 < x.S) (r t : Row) : (r*t).val x = r.val x * t.val x := by
  change total x (r.data.flatMap fun m => t.data.map (m.times ·)) = total x r.data * t.val x
  induction r.data with
  | nil => simp [total]
  | cons a as ih =>
    rw [List.flatMap_cons,total_append,total_times hs,ih,total_cons,add_mul];rfl

end Row

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
