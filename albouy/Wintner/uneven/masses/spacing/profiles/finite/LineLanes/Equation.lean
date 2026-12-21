module

public import LineLanes.Gather

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ}


abbrev Equation := List (ℕ × ℤ)

def ordered : ℕ → Equation → Bool
  | _,[] => true
  | l,(i,_)::tail => (l ≤ i) && ordered (i+1) tail

def value {A : Type} [AddCommGroup A] (x : ℕ → A) (j : ℕ) : Equation → A
  | [] => 0
  | (i,a)::tail => a • x (i+j) + value x j tail

def digit (a : ℤ) := (a%31).toNat

def code : Equation → ℕ
  | [] => 0
  | (i,a)::tail => (digit a <<< (24*i)) + code tail

noncomputable def record (j : ℕ) : Equation → ℕ[X]
  | [] => 0
  | (i,a)::tail => C (digit a)*X^(i+j) + record j tail

lemma record_eval (r : Equation) : (record j r).eval base = code r * base^j := by
  induction r with
  | nil => simp [record,code]
  | cons c r ih =>
    obtain ⟨i,t⟩:=c
    rw [record,eval_add,eval_mul,eval_C,eval_pow,eval_X,ih,code,
      add_mul,Nat.shiftLeft_eq,pow_mul,pow_add,mul_assoc]
    rfl

lemma record_bound {r : Equation} {l : ℕ} (o : ordered l r = true) (i : ℕ) :
    (record j r).coeff i ≤ if l+j ≤ i then 31 else 0 := by
  induction r generalizing l with
  | nil => simp [record]
  | cons c r ih =>
    obtain ⟨k,t⟩:=c
    simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at o
    specialize ih o.2
    rw [record,coeff_add,C_mul_X_pow_eq_monomial,coeff_monomial,Finsupp.single_apply]
    have h:=o.1
    have d : digit t ≤ 31 := by unfold digit;omega
    split_ifs at * <;> omega

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

lemma Killed.digit_smul {x : ℕ → A} (m : Killed x) (t : ℤ) :
    digit t • x j = t • x j := by
  have q:=Int.emod_add_mul_ediv t 31
  have z : (31:ℤ) • x j = 0 := by
    rw [show (31:ℤ) = ((31:ℕ):ℤ) by rfl,natCast_zsmul,m j]
  have u : (digit t : ℤ) = t % 31 := by unfold digit;omega
  rw [←natCast_zsmul,u,show t%31 = t - 31*(t/31) by omega]
  rw [sub_smul,mul_smul,smul_comm,z,smul_zero,sub_zero]

lemma sense_record {x : ℕ → A} (m : Killed x) (r : Equation) :
    sense x (record j r) = value x j r := by
  induction r with
  | nil => simp [value,record,sense]
  | cons c r ih =>
    obtain ⟨k,t⟩:=c
    rw [record,sum,atom,ih,m.digit_smul,value]

lemma value_map (f : A →+ B) (x : ℕ → A) (r : Equation) :
    value (f ∘ x) j r = f (value x j r) := by
  induction r with
  | nil => simp [value]
  | cons c r ih =>
    obtain ⟨k,t⟩:=c
    rw [value,value,ih,map_add,map_zsmul]
    rfl

lemma encoded {x : ℕ → A} (m : Killed x) {r : Equation}
    (g : ordered 0 r = true) (h : value x j r = 0) :
    Packet x 31 (code r * base^j) 0 := by
  refine ⟨record j r,fun i => (record_bound g i).trans ?_,record_eval _,?_⟩
  · split <;> decide
  exact (sense_record m r).trans h

end LineLanes
