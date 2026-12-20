module

public import EqualStep.Bucket
public import EqualStep.Digits

@[expose] public section
namespace EqualStep.Pack
open Finset

/-! Arithmetic of rational expressions with integral numerator, mixed-radix
exponents and a certified bound on the sum of absolute coefficients. -/

structure Site where
  base : ℕ
  radix : List ℕ

structure Wire where
  code : ℤ
  weight : ℤ
  degree : List ℕ
  den : ℕ
  ok : Bool

def mono (s : Site) (k : ℕ) (a : ℤ) (d : ℕ) : Wire :=
  ⟨a*(s.base:ℤ)^k,a.natAbs,digits s.radix k,d,decide (d≠0)⟩

def constant (s : Site) (a : ℤ) : Wire := mono s 0 a 1
def unit (s : Site) (k : ℕ) : Wire := mono s k 1 1

def neg (x : Wire) : Wire := ⟨-x.code,x.weight,x.degree,x.den,x.ok⟩

def total (x y : Wire) : Wire :=
  let m:=x.den.lcm y.den
  let a:ℤ:=↑(m/x.den)
  let b:ℤ:=↑(m/y.den)
  ⟨a*x.code+b*y.code,a*x.weight+b*y.weight,upper x.degree y.degree,m,x.ok && y.ok⟩

def rawProduct (s : Site) (x y : Wire) : Wire :=
  let d:=joint x.degree y.degree
  ⟨x.code*y.code,x.weight*y.weight,d,x.den*y.den,x.ok && y.ok && room s.radix d⟩

def vanishes (s : Site) (x : Wire) : Bool :=
  x.ok && decide (x.weight < (s.base:ℤ)) && x.code == 0

/-- Zero factors are checked before carrying degree bounds into the next product. -/
def times (s : Site) (x y : Wire) : Wire :=
  if vanishes s x then constant s 0
  else if vanishes s y then constant s 0
  else rawProduct s x y

def Sound (s : Site) (X : List ℝ) (x : Wire) (r : ℝ) : Prop :=
  x.ok=true → x.den≠0 ∧
    ∃ (ι : Type) (_ : Nonempty ι) (_ : Fintype ι) (a : ι→ℤ) (k : ι→ℕ),
      (∀ i, fits s.radix x.degree (k i)) ∧
      (∑ i, |a i|) ≤ x.weight ∧
      (∑ i, a i*(s.base:ℤ)^(k i))=x.code ∧
      (∑ i, (a i:ℝ)*tag s.radix X (k i))=(x.den:ℝ)*r

variable {s : Site} {X : List ℝ} {x y : Wire} {r t : ℝ}

lemma Sound.test (a : Sound s X x r) (b : vanishes s x=true) : r=0 := by
  simp only [vanishes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at b
  obtain ⟨d,ι,_,_,w,k,_,h,g,e⟩:=a b.1.1
  have l := transfer _ w k (h.trans_lt b.1.2) (g.trans b.2) (tag s.radix X)
  rw [e] at l
  exact (mul_eq_zero.mp l).resolve_left (by exact_mod_cast d)

lemma atom (s : Site) (X : List ℝ) (k : ℕ) (a : ℤ) (d : ℕ) :
    Sound s X (mono s k a d) (a*tag s.radix X k/d) := by
  intro h
  have e : d≠0 := of_decide_eq_true h
  refine ⟨e,Unit,inferInstance,inferInstance,(fun _ => a),(fun _ => k),
    (fun _ => fits_digits _ _),?_,?_,?_⟩
  · simp [mono]
  · simp [mono]
  · simp only [Fintype.sum_unique,mono]
    field_simp

lemma const (s : Site) (X : List ℝ) (a : ℤ) : Sound s X (constant s a) a := by
  simpa only [constant,tag_zero,mul_one,Nat.cast_one,div_one] using atom s X 0 a 1

lemma generator (s : Site) (X : List ℝ) (k : ℕ) :
    Sound s X (unit s k) (tag s.radix X k) := by
  simpa only [unit,Int.cast_one,one_mul,Nat.cast_one,div_one] using atom s X k 1 1

lemma Sound.minus (a : Sound s X x r) : Sound s X (neg x) (-r) := by
  intro h
  obtain ⟨d,ι,i,j,w,k,f,l,g,e⟩:=a h
  refine ⟨d,ι,i,j,fun t => -w t,k,f,?_,?_,?_⟩
  · simpa only [abs_neg,neg] using l
  · simp only [neg_mul,sum_neg_distrib,g,neg]
  · simp only [Int.cast_neg,neg_mul,sum_neg_distrib,e,neg,mul_neg]

end EqualStep.Pack
