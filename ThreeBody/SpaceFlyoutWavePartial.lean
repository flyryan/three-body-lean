module

public import ThreeBody.SpaceFlyoutWaveSymbols

/-! # Fast construction of seven weighted derivatives and the rotation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Row
def retain (t : Term) : Bool := t.coeff != 0

def entries (n : ℕ) (i : Axis) (ts : List Term) :=
  (ts.map (fun t => t.diff n i)).filter retain

def diff (r : Row) (n : ℕ) (i : Axis) : Row := ⟨entries n i r.data⟩

lemma entries_cons (n : ℕ) (i : Axis) (t : Term) (ts : List Term) :
    total x (entries n i (t::ts)) = (t.diff n i).val x + total x (entries n i ts) := by
  by_cases hh : (t.diff n i).coeff = 0
  · simp only [entries,List.map_cons,List.filter_cons,retain,hh,bne_self_eq_false,
      Bool.false_eq_true,↓reduceIte,Term.val,Rat.cast_zero,zero_mul,zero_add]
  simp only [entries,List.map_cons,List.filter_cons,retain,hh,bne_iff_ne,ne_eq,not_false_eq_true,
    ↓reduceIte,total_cons]

lemma row_deriv (h : Dynamics W s l) (hs : 0 < (W s).S) (ts : List Term) (n : ℕ) :
    Slope l s (fun v => ((W v).Z:ℂ)^n*total (W v) ts)
      (((W s).Z:ℂ)^n * (pairWith (W s) (fun i => total (W s) (entries n i ts)) -
        (W s).χ*total (W s) ts)) := by
  induction ts with
  | nil =>
    simpa only [total,entries,List.map_nil,List.filter_nil,List.sum_nil,pairWith,combine,
      zero_mul,mul_zero,add_zero,sub_zero] using Slope.constant l s 0
  | cons t ts ih =>
    have hd := (t.derivative h hs n).add ih
    simp only [total_cons,entries_cons,pair_add,mul_add]
    apply hd.change_rate
    ring

lemma derivative (h : Dynamics W s l) (hs : 0 < (W s).S) (r : Row) (n : ℕ) :
    Slope l s (fun v => ((W v).Z:ℂ)^n*r.val (W v))
      (((W s).Z:ℂ)^n * (pairWith (W s) (fun i => (r.diff n i).val (W s)) -
        (W s).χ*r.val (W s))) :=
  row_deriv h hs r.data n

end Row

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
