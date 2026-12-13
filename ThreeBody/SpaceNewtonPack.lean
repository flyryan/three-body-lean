module

public import ThreeBody.SpaceLocalPoly

/-! # Signed coefficient bounds for exact integer convolution -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

lemma cost_plus (p q : Coeff) : cost (plus p q) ≤ cost p + cost q := by
  induction p generalizing q with
  | nil => simp [plus,cost]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,cost]
    | cons b q =>
      simp only [plus,cost]
      have := Int.natAbs_add_le a b
      have := ih q
      omega

lemma cost_times (a : ℤ) (p : Coeff) : cost (times a p) = a.natAbs * cost p := by
  induction p with
  | nil => simp [times,cost]
  | cons x p ih =>
    change cost ((a*x)::times a p) = _
    rw [cost,cost,Int.natAbs_mul,ih,mul_add]

lemma cost_mul (p q : Coeff) : cost (convolution p q) ≤ cost p * cost q := by
  induction p with
  | nil => simp [cost,convolution]
  | cons a p ih =>
    rw [convolution]
    apply (cost_plus _ _).trans
    rw [cost_times,cost,cost,add_mul,Int.natAbs_zero,zero_add]
    exact Nat.add_le_add_left ih _

lemma cost_cut (p : Coeff) (n : ℕ) :
    cost (p.take n) + cost (p.drop n) = cost p := by
  induction n generalizing p with
  | zero => simp [cost]
  | succ n ih =>
    cases p with
    | nil => simp [cost]
    | cons x p => simp [cost,add_assoc,ih]

lemma plus_length (p q : Coeff) : (plus p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [plus]
  | cons x p ih =>
    cases q with
    | nil => simp [plus]
    | cons y q =>
      simp only [plus,List.length_cons,ih]
      omega

lemma convolution_length (x : ℤ) (p q : Coeff) :
    (convolution (x::p) q).length = p.length + max q.length 1 := by
  induction p generalizing x with
  | nil =>
    simp [convolution,plus_length,times]
  | cons a p ih =>
    rw [convolution,plus_length,List.length_cons,List.length_cons,ih]
    simp only [times,List.length_map]
    omega

/-- Exact integer evaluation for proving the packing identities. -/
def evalInt (b : ℤ) : Coeff → ℤ
  | [] => 0
  | x::p => x + b * evalInt b p

theorem eval_cast (b : ℤ) (p : Coeff) : (evalInt b p : ℝ) = ev p b := by
  induction p with
  | nil => simp [ev,evalInt]
  | cons x p ih => rw [evalInt,ev,Int.cast_add,Int.cast_mul,ih]

lemma eval_mul (b : ℤ) (p q : Coeff) :
    evalInt b (convolution p q) = evalInt b p * evalInt b q := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_mul,eval_cast,eval_cast,eval_cast,convolution_ev]

lemma eval_add (b : ℤ) (p q : Coeff) :
    evalInt b (p ++ q) = evalInt b p + evalInt b q * b^p.length := by
  induction p with
  | nil => simp [evalInt]
  | cons x p ih =>
    simp only [List.cons_append,evalInt,ih,List.length_cons,pow_succ]
    ring

lemma eval_cut (b : ℤ) (p : Coeff) (n : ℕ) (hn : n ≤ p.length) :
    evalInt b p = evalInt b (p.take n) + evalInt b (p.drop n) * b^n := by
  simpa only [List.take_append_drop,List.length_take,min_eq_left hn] using
    eval_add b (p.take n) (p.drop n)

lemma eval_estimate (hb : 1 ≤ b) (hp : p.length ≤ n+1) :
    |evalInt b p| ≤ cost p * b^n := by
  induction n generalizing p with
  | zero =>
    match p with
    | [] => simp [evalInt,cost]
    | [a] => simp [evalInt,cost]
    | _::_::_ => simp at hp
  | succ n ih =>
    cases p with
    | nil => simp [evalInt,cost]
    | cons x p =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hp
      rw [evalInt,cost,Nat.cast_add,Int.natCast_natAbs,add_mul]
      apply (abs_add_le _ _).trans
      apply add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb))
      rw [abs_mul,abs_of_pos (show 0 < b by omega),pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih hp) (by omega : 0 ≤ b)).trans_eq (by ring)

end Newton

end ThreeBody.Space
