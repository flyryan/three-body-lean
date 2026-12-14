module

public import ThreeBody.SpaceNewtonRibbonCode

/-! # Real evaluation, differentiation and endpoint identities on a bivariate panel -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}

abbrev Table := List Coeff

noncomputable def val : Table → ℝ → ℝ → ℝ
  | [],_,_ => 0
  | a::r,x,t => ev a x + t * val r x t

def timesFrom (i : ℕ) : Table → Table
  | [] => []
  | a::r => times i a :: timesFrom (i+1) r

def diff : Table → Table
  | [] => []
  | _::r => timesFrom 1 r

def left (f : Table) : Coeff := f.headD []
def right : Table → Coeff
  | [] => []
  | a::r => plus a (right r)

def middle : Table → Coeff
  | [] => []
  | a::r => plus (times (1 <<< (r.length+1)) a) (middle r)

def denom (f : Table) : ℕ := 1 <<< f.length

def mass : Table → ℕ
  | [] => 0
  | a::r => cost a + mass r

lemma val_from (f : Table) (x t : ℝ) (i : ℕ) :
    val (timesFrom i f) x t = i * val f x t + t * val (diff f) x t := by
  induction f generalizing i with
  | nil => simp [timesFrom,val,diff]
  | cons a r ih =>
    rw [timesFrom, val, times_ev, val, diff, ih, ih 1]
    push_cast
    ring

lemma val_deriv (f : Table) (x t : ℝ) : HasDerivAt (val f x) (val (diff f) x t) t := by
  induction f with
  | nil => exact hasDerivAt_const t (0:ℝ)
  | cons a r ih =>
    rw [diff, val_from, Nat.cast_one, one_mul,
      show val (a::r) x = fun t => ev a x + t*val r x t from funext fun t => by rw [val]]
    simpa only [one_mul, id_eq, Pi.mul_apply] using
      (((hasDerivAt_id' t).mul ih).const_add (ev a x))

lemma val_code (p S : ℕ) (f : Table) (x t : ℝ) :
    Code.Says p S x t (Code.rect p S f) (val f x t) := by
  induction f with
  | nil => exact Code.says_zero
  | cons a _ ih => exact (Code.says_row a).plus ih.shiftT

lemma val_left (f : Table) (x : ℝ) : val f x 0 = ev (left f) x := by
  cases f <;> simp [val,ev,left]

lemma val_right (f : Table) (x : ℝ) : val f x 1 = ev (right f) x := by
  induction f with
  | nil => rfl
  | cons a _ ih => simp [val,right,plus_ev,ih]

lemma denom_eq (f : Table) : denom f = 2^f.length := by
  simp [denom,Nat.shiftLeft_eq]

lemma val_middle (f : Table) (x : ℝ) :
    ev (middle f) x = denom f * val f x (1/2) := by
  induction f with
  | nil => simp [middle,val,ev]
  | cons a r ih =>
    rw [middle,plus_ev,times_ev,Nat.shiftLeft_eq,ih,denom_eq,denom_eq,val,List.length_cons]
    push_cast
    rw [pow_succ]
    ring

lemma eval_cost (r : Coeff) (hx : |x| ≤ 1) : |ev r x| ≤ cost r := by
  induction r with
  | nil => simp [ev,cost]
  | cons a _ ih =>
    rw [cost,ev,Nat.cast_add,cast_abs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans ih

lemma val_cost (f : Table) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |val f x t| ≤ mass f := by
  induction f with
  | nil => simp [val,mass]
  | cons a _ ih =>
    rw [val,mass,Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add (eval_cost a hx) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

/-- Bounds for all x in [-1,1] and t in [0,1]. -/
def lo (r : Coeff) : ℤ := 2*r.headD 0 - cost r
def low (f : Table) : ℤ := 2*(left f).headD 0 - mass f

lemma lo_le (r : Coeff) (hx : |x| ≤ 1) : (lo r:ℝ) ≤ ev r x := by
  cases r with
  | nil => simp [lo,ev,cost]
  | cons a r =>
    have hu : |x * ev r x| ≤ cost r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (eval_cost r hx)
    simp only [lo,List.headD_cons,ev,cost]
    push_cast
    linarith [le_abs_self (a:ℝ), (abs_le.mp hu).1]

lemma low_le (f : Table) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    (low f:ℝ) ≤ val f x t := by
  cases f with
  | nil => simp [low,left,val,mass]
  | cons a r =>
    have hu : |t * val r x t| ≤ mass r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (val_cost r hx ht)
    have he := lo_le a hx
    simp only [low,left,List.headD_cons,val,mass,lo] at he ⊢
    push_cast at he ⊢
    linarith [(abs_le.mp hu).1]

end Ribbon

end Newton

end ThreeBody.Space
