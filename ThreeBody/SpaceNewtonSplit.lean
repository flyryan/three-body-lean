module

public import ThreeBody.SpaceNewtonPack

/-! # Exact divide-and-conquer packing and balanced recovery -/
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

def packAux (k : ℕ) : ℕ → Coeff → ℤ
  | 0,_ => 0
  | n+1,p =>
    if p.length ≤ 1 then p.headD 0 else
    let m := p.length / 2
    packAux k n (p.take m) + (packAux k n (p.drop m) <<< (k*m))

def high (n : ℕ) (x : ℤ) : ℤ := (x + ((1:ℤ) <<< (n-1))) >>> n

def unpackAux (k : ℕ) : ℕ → ℕ → ℤ → Coeff
  | 0,_,_ => []
  | n+1,j,x =>
    if j = 0 then [] else if j = 1 then [x] else
    let m := j / 2
    let hi := high (k*m) x
    unpackAux k n m (x - (hi <<< (k*m))) ++ unpackAux k n (j-m) hi

lemma pack_eq (k : ℕ) (hn : p.length ≤ n) :
    packAux k n p = evalInt (2^k) p := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [this,packAux,evalInt]
  | succ n ih =>
    rw [packAux]
    split
    next h =>
      match p with
      | [] => rfl
      | [x] => simp [evalInt]
      | _::_::_ => simp at h
    next h =>
      dsimp only
      rw [ih (by rw [List.length_take]; omega),ih (by rw [List.length_drop]; omega),
        Int.shiftLeft_eq,pow_mul]
      exact (eval_cut _ _ _ (by omega)).symm

lemma high_right {a b : ℤ} (hk : 0 < k) (ha : 2*|a| < (2:ℤ)^k) :
    high k (a + b*2^k) = b := by
  have he : (2:ℤ)^k = 2^(k-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel hk]
  have := neg_le_abs a
  have := le_abs_self a
  have hn : 0 ≤ a + (2:ℤ)^(k-1) := by omega
  have hp : a + (2:ℤ)^(k-1) < 2^k := by omega
  rw [high,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,Int.shiftLeft_eq,one_mul,add_right_comm,
    Int.add_mul_ediv_right _ _ (by positivity),Int.ediv_eq_zero_of_lt hn hp,zero_add]

lemma high_cut (hk : 0 < k) (ha : 2*cost p < 2^k) (hj : 0 < j) (hn : j ≤ p.length) :
    high (k*j) (evalInt (2^k) p) = evalInt (2^k) (p.drop j) := by
  rw [eval_cut (2^k) p j hn,←pow_mul]
  apply high_right (Nat.mul_pos hk hj)
  have hb : 1 ≤ (2:ℤ)^k := one_le_pow₀ (by norm_num)
  have he := eval_estimate (p := p.take j) (n := j-1) hb
    (by rw [List.length_take]; omega)
  have hc := cost_cut p j
  have hp : 2*(cost (p.take j):ℤ) < (2:ℤ)^k := by
    exact_mod_cast (show 2*cost (p.take j) < 2^k by omega)
  calc
    _ ≤ 2*((cost (p.take j):ℤ)*(2^k:(ℤ))^(j-1)) := by gcongr
    _ < (2^k:ℤ)*(2^k:ℤ)^(j-1) := by rw [←mul_assoc]; gcongr
    _ = (2:ℤ)^(k*j) := by rw [←pow_succ',Nat.sub_add_cancel hj,pow_mul]

end Newton

end ThreeBody.Space
