module

public import Moor.Motion

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
def Erased (f:ℝ→ℝ) (n:ℕ) := ∀ i<n, row f i=0

namespace Erased

lemma any (f:ℝ→ℝ) : Erased f 0 := fun _ h=>False.elim (Nat.not_lt_zero _ h)
lemma one (p:row f 0=0) : Erased f 1:=by
  intro i h
  rw [show i=0 by omega,p]

lemma add (a:Erased f n) (b:row f n=0) : Erased f (n+1):=by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | e
  · exact b
  exact a i e

lemma reduce (a:Erased f n) (b:i≤n) : Erased f i:=fun j h=>a j (lt_of_lt_of_le h b)

lemma lower (p:Erased f n) (a:All f) (b:All g) :
    row (fun t=>g t*f t) n=row g 0*row f n:=by
  rw [row_mul b a,Finset.sum_eq_single_of_mem (0,n)
    (Finset.mem_antidiagonal.mpr (Nat.zero_add _))]
  intro x m h
  have e:=Finset.mem_antidiagonal.mp m
  rw [p x.2 (by by_contra! t; exact h (Prod.ext (by dsimp;omega) (by dsimp;omega))),mul_zero]

lemma drive (p:Erased f n) (a:All f) (b:All g) (d:Jetty.Flow f g):
    row g n=δ (row f n)-pc (n/3:ℝ)*row f n:=by
  rw [motion a b d,carry]
  split_ifs with y
  · ring
  rw [p (n-3) (by omega),map_zero,mul_zero,add_zero]

end Erased

lemma eig (e : δ A=B*A) (z : ∀ n:ℕ,cc B + n≠0) : A=0:=by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    have v:=congrArg (coef n) e
    rw [δ_coeff,PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n)
      (Finset.mem_antidiagonal.mpr (Nat.zero_add _))] at v
    · change -(n:ℝ)*coef n A=coef 0 B * coef n A at v
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at v
      apply (mul_eq_zero.mp (show (cc B+n)*coef n A=0 by linarith)).resolve_left (z n)
    intro x m h
    have r:=Finset.mem_antidiagonal.mp m
    rw [ih x.2 (by by_contra! t; exact h (Prod.ext (by dsimp;omega) (by dsimp;omega))),mul_zero]

end Moor
