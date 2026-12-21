module

public import LineJet.Merge

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

structure Expr where
  terms : Terms
  den : ℕ
  live : den≠0

namespace Expr
def val (E : Env) (a : Expr) := value E a.terms/(a.den:ℝ)

def atom (k : ℕ) : Expr := ⟨[(k,1)],1,one_ne_zero⟩
def integer (n : ℤ) : Expr := ⟨emit 1 n [],1,one_ne_zero⟩
def rat (n : ℤ) (d : ℕ) : Expr :=
  if h : d=0 then integer 0 else ⟨emit 1 n [],d,h⟩
def add (a b : Expr) : Expr :=
  let d:=a.den.lcm b.den
  ⟨merge (push 1 (d/a.den:ℕ) a.terms) (push 1 (d/b.den:ℕ) b.terms),d,
    Nat.lcm_ne_zero a.live b.live⟩
def neg (a : Expr) : Expr := ⟨push 1 (-1) a.terms,a.den,a.live⟩
def mul (a b : Expr) : Expr :=
  ⟨product a.terms b.terms,a.den*b.den,mul_ne_zero a.live b.live⟩

instance (n : ℕ) : OfNat Expr n := ⟨integer n⟩
instance : Neg Expr := ⟨neg⟩
instance : Add Expr := ⟨add⟩
instance : Sub Expr := ⟨fun a b=>a+ -b⟩
instance : Mul Expr := ⟨mul⟩

def power (x : Expr) : ℕ→Expr
  | 0 => 1
  | n+1 => power x n*x
instance : Pow Expr ℕ := ⟨power⟩

def zeroTest (a : Expr) : Bool:=a.terms.isEmpty

variable (E : Env) (a b : Expr)

lemma eval_atom (k : ℕ) : val E (atom k)=read E k := by
  simp [val,atom,value]

lemma eval_integer (n : ℤ) : val E (integer n)=(n:ℝ) := by
  simp only [val,integer,value_emit,read_one,value,Nat.cast_one,mul_one,add_zero,div_one]

lemma eval_nat (n : ℕ) : val E (ofNat(n))=(n:ℝ) := by
  change val E (integer ↑n)=_
  rw [eval_integer,Int.cast_natCast]

lemma eval_rat (n : ℤ) (d : ℕ) : val E (rat n d)=n/(d:ℝ) := by
  by_cases j : d=0
  · simp [rat,j,eval_integer]
  simp only [rat,dite_eq_right j,val,value_emit,read_one,value,mul_one,add_zero]

lemma valid : (a.den:ℝ)≠0 := by exact_mod_cast a.live

lemma eval_add : val E (a+b)=val E a+val E b := by
  change val E (add a b)=_
  let D:=a.den.lcm b.den
  have k : (D:ℝ)≠0 := by exact_mod_cast Nat.lcm_ne_zero a.live b.live
  have v : (↑(D/a.den:ℕ):ℝ)=(D:ℝ)/a.den :=
    (eq_div_iff (valid _)).mpr (by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_left _ _))
  have w : (↑(D/b.den:ℕ):ℝ)=(D:ℝ)/b.den :=
    (eq_div_iff (valid _)).mpr (by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_lcm_right _ _))
  simp only [val,add,value_merge,value_push,read_one,Int.cast_natCast,mul_one]
  rw [v,w,div_eq_iff k]
  ring

lemma eval_neg : val E (-a)= -val E a := by
  change val E (neg a)=_
  simp [val,neg,value_push,read_one,neg_div]

lemma eval_sub : val E (a-b)=val E a-val E b := by
  change val E (a+ -b)=_
  rw [eval_add,eval_neg,sub_eq_add_neg]

lemma eval_mul : val E (a*b)=val E a*val E b := by
  change val E (mul a b)=_
  simp only [val,mul,value_product,Nat.cast_mul,div_mul_div_comm]

lemma eval_pow (n : ℕ) : val E (a^n)=val E a^n := by
  induction n with
  | zero => change val E (1:Expr)=val E a^0;simpa using eval_nat E 1
  | succ n ih =>
    change val E (a^n*a)=_
    rw [eval_mul,ih,pow_succ]

lemma zero_of_test (h : zeroTest a=true) : val E a=0 := by
  have h₀ : a.terms=[]:=by simpa [zeroTest] using h
  simp [val,h₀,value]

lemma eq_of_test (h : zeroTest (a-b)=true) : val E a=val E b :=
  sub_eq_zero.mp ((eval_sub E a b).symm.trans (zero_of_test E _ h))
end Expr

end LineJet
