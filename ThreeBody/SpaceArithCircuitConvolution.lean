module

public import ThreeBody.SpaceArithCircuitCell

/-! # One new coefficient of an instruction from its predecessors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

namespace Circuit

open Polynomial
variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}
  {n m i j k : ℕ}

/-- Convolving degree n uses n+1 products, including degree zero. -/
def convolve (A : Ops α) (h : History α) (i j n : ℕ) : α :=
  (n+1).fold (fun k _ acc =>
    A.add acc (A.mul (cell A h i k) (cell A h j (n-k)))) (A.literal 0)

lemma fold_sum (H : Models A Rel) {a : ℕ → α} {b : ℕ → ℝ}
    (m : ℕ) (ha : ∀ k < m, Rel (a k) (b k)) :
    Rel (m.fold (fun k _ acc => A.add acc (a k)) (A.literal 0)) (∑ k ∈ Finset.range m, b k) := by
  induction m with
  | zero => simpa using H.zero
  | succ m ih =>
    rw [Nat.fold_succ,Finset.sum_range_succ]
    exact H.add (ih (fun k hk => ha k (by omega))) (ha _ (by omega))

variable {h : History α} {w : Array ℝ[X]}

lemma convolve_spec (H : Models A Rel) (hc : Covers A Rel (n+1) h w) (hs : h.size = w.size)
    (i j : ℕ) :
    Rel (convolve A h i j n) ((read formalOps w i * read formalOps w j).coeff n) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun k l => (read formalOps w i).coeff k * (read formalOps w j).coeff l)]
  exact fold_sum H (a := fun k => A.mul (cell A h i k) (cell A h j (n-k))) (n+1)
    (fun k hk => H.mul (hc.valid H hs i k hk) (hc.valid H hs j (n-k) (by omega)))

def Op.step (A : Ops α) (h : History α) (i j n : ℕ) : Op → α
  | .plus => A.add (cell A h i n) (cell A h j n)
  | .minus => A.sub (cell A h i n) (cell A h j n)
  | .times => convolve A h i j n

lemma Op.step_spec (H : Models A Rel) (hc : Covers A Rel (n+1) h w) (hs : h.size = w.size)
    (i j : ℕ) (o : Op) :
    Rel (o.step A h i j n)
      ((o.act formalOps (read formalOps w i) (read formalOps w j)).coeff n) := by
  have hi := hc.valid H hs i n (Nat.lt_succ_self n)
  have hj := hc.valid H hs j n (Nat.lt_succ_self n)
  cases o with
  | plus =>
    rw [Op.act]
    change Rel _ ((_+_ : ℝ[X]).coeff n)
    rw [coeff_add]
    exact H.add hi hj
  | minus =>
    rw [Op.act]
    change Rel _ ((_-_ : ℝ[X]).coeff n)
    rw [coeff_sub]
    exact H.sub hi hj
  | times => exact convolve_spec H hc hs i j

end Circuit

end Arithmetic

end ThreeBody.Space
