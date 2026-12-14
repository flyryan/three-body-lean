module

public import ThreeBody.SpaceNewtonSecOptic

/-! # One-pass bounds on parameter changes of ordinary and bivariate polynomial tables. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

/-- Absolute coefficient sum and its derivative analogue in one pass. -/
def rowBudget : Coeff → ℕ × ℕ
  | [] => (0,0)
  | a::p => let b := rowBudget p; (a.natAbs + b.1,b.1+b.2)
def freq (p : Coeff) := (rowBudget p).2
def tableFreq : Table → ℕ
  | [] => 0
  | p::r => freq p + tableFreq r

lemma rowBudget_eq (p : Coeff) : (rowBudget p).1 = cost p ∧
    ((rowBudget p).2:ℤ) = Recover.tailCost p := by
  induction p with
  | nil => simp [rowBudget,cost,Recover.tailCost]
  | cons a p ih => simp [rowBudget,cost,Recover.tailCost,ih.1,ih.2]

lemma sec_ev (p : Coeff) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |ev p x-ev p y| ≤ (freq p:ℝ)*|x-y| := by
  have he := Recover.tail_lip p hy hx
  rw [←(rowBudget_eq p).2,Int.cast_natCast] at he
  exact he

lemma sec_val (p : Table) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    |val p x t-val p y t| ≤ (tableFreq p:ℝ)*|x-y| := by
  induction p with
  | nil => simp [val,tableFreq]
  | cons a p ih =>
    rw [val,val,tableFreq,Nat.cast_add,add_mul,add_sub_add_comm,←mul_sub]
    refine (abs_add_le _ _).trans (add_le_add (sec_ev _ hx hy) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans ih

def Narrow (R : ℕ) (p : Table) (K : ℕ) : Prop :=
  mass p ≤ K*R ∧ tableFreq p ≤ R
instance (R K : ℕ) (p : Table) : Decidable (Narrow R p K) := by
  unfold Narrow; infer_instance

lemma narrow {p : Table} {K : ℕ} (hr : 0 < R) (hp : Narrow R p K)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    Bound |x-y| K 1 (atScale R p x t) (atScale R p y t) := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  have hb (z : ℝ) (hz : |z| ≤ 1) : |atScale R p z t| ≤ (K:ℝ) := by
    rw [atScale,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact (val_cost p hz ht).trans (by exact_mod_cast hp.1)
  refine scal (hb x hx) (hb y hy) ?_
  rw [atScale,atScale,← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,one_mul,mul_comm]
  exact (sec_val p hx hy ht).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.2) (abs_nonneg _))

def spanFreq (p : Tip) : ℕ := tableFreq p.1 + tableFreq p.2.1 + tableFreq p.2.2
def netFreq (p : Net) : ℕ := max (spanFreq p.1) (max (spanFreq p.2.1) (spanFreq p.2.2))

lemma tip_lip (p : Tip) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    ‖tip p x t-tip p y t‖ ≤ (spanFreq p:ℝ)*|x-y| := by
  refine (norm_le_abs _).trans ?_
  rw [spanFreq,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (add_le_add (sec_val _ hx hy ht) (sec_val _ hx hy ht)) (sec_val _ hx hy ht)

lemma net_lip (p : Net) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    ‖net p x t-net p y t‖ ≤ (netFreq p:ℝ)*|x-y| := by
  simp only [net,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,netFreq,Nat.cast_max]
  refine max_le ?_ (max_le ?_ ?_)
  · exact (tip_lip _ hx hy ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · exact (tip_lip _ hx hy ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
  exact (tip_lip _ hx hy ht).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))

end Ribbon.Sec

end Newton

end ThreeBody.Space
