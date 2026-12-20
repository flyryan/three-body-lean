module

public import LinePack.Balance
public import LinePack.Monomials

@[expose] public section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [CommRing K]

/- The base and address scheme are fixed throughout a certificate. The
absolute budget bounds the uncollected integer coefficients. -/
structure Cell (s : Site) where
  code : ℤ
  weight : ℤ
  degree : List ℕ
  ok : Bool

variable {s : Site}

def atom (s : Site) (k : ℕ) (a : ℤ) : Cell s :=
  ⟨a*(s.base:ℤ)^k,a.natAbs,digits s.radix k,true⟩

def scalar (s : Site) (a : ℤ) := atom s 0 a

instance : Zero (Cell s) := ⟨scalar s 0⟩
instance : Neg (Cell s) := ⟨fun x=>⟨-x.code,x.weight,x.degree,x.ok⟩⟩
instance : Add (Cell s) :=
  ⟨fun x y=>⟨x.code+y.code,x.weight+y.weight,upper x.degree y.degree,x.ok && y.ok⟩⟩
instance : Sub (Cell s) := ⟨fun x y=>x+ -y⟩

def raw (x y : Cell s) : Cell s :=
  let d:=joint x.degree y.degree
  ⟨x.code*y.code,x.weight*y.weight,d,x.ok && y.ok && room s.radix d⟩

def blank (x : Cell s) : Bool := x.ok && x.weight == 0
def product (x y : Cell s) : Cell s :=
  if blank x then 0 else if blank y then 0 else raw x y
instance : Mul (Cell s) := ⟨product⟩

def verify (n : ℕ) (x : Cell s) : Bool :=
  x.ok && decide (2*x.weight < (s.base:ℤ)) && clean s.base n x.code

def Sound (X : List K) (x : Cell s) (r : K) : Prop :=
  x.ok=true →
    ∃ (ι : Type) (_ : Nonempty ι) (_ : Fintype ι) (a : ι→ℤ) (k : ι→ℕ),
      (∀ i, fits s.radix x.degree (k i)) ∧
      (∑ i, |a i|) ≤ x.weight ∧
      (∑ i, a i*(s.base:ℤ)^(k i))=x.code ∧
      (∑ i, (a i:K)*tag s.radix X (k i))=r

variable {X : List K} {x y : Cell s} {r t : K}

lemma Sound.test [CharP K 67] {n : ℕ} (p : Sound X x r) (g : verify n x=true) : r=0 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨ι,_,_,c,k,_,h,b,e⟩:=p g.1.1
  rw [←b] at g
  rw [←e]
  exact decode (by have:=g.1.2; omega) g.2 _

lemma Sound.empty (p : Sound X x r) (g : blank x=true) : r=0 := by
  simp only [blank,Bool.and_eq_true,beq_iff_eq] at g
  obtain ⟨ι,_,_,a,k,_,h,_,e⟩:=p g.1
  rw [←e]
  apply sum_eq_zero
  intro i hi
  have b:=single_le_sum (f:=fun j=>|a j|) (fun j _=>abs_nonneg _) hi
  rw [abs_nonpos_iff.mp (b.trans (h.trans g.2.le)),Int.cast_zero,zero_mul]

lemma mono (s : Site) (X : List K) (k : ℕ) (a : ℤ) :
    Sound X (atom s k a) (a*tag s.radix X k) := by
  intro _
  refine ⟨Unit,inferInstance,inferInstance,fun _=>a,fun _=>k,fun _=>fits_digits _ _,?_,?_,?_⟩
  all_goals simp [atom]

lemma const (s : Site) (X : List K) (a : ℤ) : Sound X (scalar s a) a := by
  simpa only [scalar,tag_zero,mul_one] using mono s X 0 a

lemma zero (s : Site) (X : List K) : Sound X (0:Cell s) 0 := by
  change Sound X (scalar s 0) 0
  simpa only [Int.cast_zero] using const s X 0

lemma unit (s : Site) (X : List K) (k : ℕ) :
    Sound X (atom s k 1) (tag s.radix X k) := by
  simpa only [Int.cast_one,one_mul] using mono s X k 1

end LinePack
