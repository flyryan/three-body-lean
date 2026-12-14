module

public import ThreeBody.SpaceNewtonRibbonDerivatives

/-! # An executable exact arithmetic circuit for the panel residuals -/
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

structure Code where
  mass : ℕ
  deg : ℕ
  len : ℕ
  word : ℤ

namespace Code

def zero : Code := ⟨0,0,0,0⟩
def const (r : ℤ) : Code := ⟨r.natAbs,0,1,r⟩
def plus (u v : Code) : Code :=
  ⟨u.mass+v.mass,max u.deg v.deg,max u.len v.len,u.word+v.word⟩
def prod (u v : Code) : Code :=
  ⟨u.mass*v.mass,u.deg + v.deg,u.len + v.len,u.word*v.word⟩
def times (r : ℤ) (u : Code) := (const r).prod u
def minus (u v : Code) := u.plus (v.times (-1))
def sq (u : Code) := u.prod u

def shiftX (p : ℕ) (u : Code) : Code :=
  ⟨u.mass,u.deg+1,u.len+2,u.word <<< p⟩
def shiftT (p S : ℕ) (u : Code) : Code :=
  ⟨u.mass,u.deg,u.len+(S+1),u.word <<< (p*S)⟩

def row (p : ℕ) : Coeff → Code
  | [] => zero
  | a::r => (const a).plus ((row p r).shiftX p)

def rect (p S : ℕ) : List Coeff → Code
  | [] => zero
  | a::r => (row p a).plus ((rect p S r).shiftT p S)

def Says (p S : ℕ) (x t : ℝ) (u : Code) (y : ℝ) : Prop :=
  Rep p S x t 0 u.mass u.deg u.len u.word y

variable {A B : Code}

lemma says_zero : Says p S x t zero 0 := .nil

lemma says_const (r : ℤ) : Says p S x t (const r) r := by
  have hx := Rep.term (p:=p) (S:=S) (x:=x) (t:=t) (n:=0) 0 0 r (by omega)
  unfold Says const
  simpa using hx

lemma Says.plus (ha : Says p S x t A y) (hb : Says p S x t B z) :
    Says p S x t (A.plus B) (y+z) := Rep.plus ha hb

lemma Says.prod (ha : Says p S x t A y) (hb : Says p S x t B z) :
    Says p S x t (A.prod B) (y*z) := Rep.mul ha hb

lemma Says.times (ha : Says p S x t A y) (r : ℤ) :
    Says p S x t (A.times r) ((r:ℝ)*y) := (says_const r).prod ha

lemma Says.minus (ha : Says p S x t A y) (hb : Says p S x t B z) :
    Says p S x t (A.minus B) (y-z) := by
  simpa only [Code.minus,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using ha.plus (hb.times (-1))

lemma Says.sq (ha : Says p S x t A y) : Says p S x t A.sq (y^2) := by
  rw [pow_two]; exact ha.prod ha

lemma Says.shiftX (ha : Says p S x t A y) :
    Says p S x t (A.shiftX p) (x*y) := by
  have he := Rep.mul_term ha 0 1 1
  simp only [zero_mul,zero_add,Nat.sub_zero,pow_one,mul_one,Int.cast_one,pow_zero,one_mul,
    Int.natAbs_one,Int.natCast_pow] at he
  unfold Says Code.shiftX
  rw [Int.shiftLeft_eq, mul_comm x]; exact he

lemma Says.shiftT (ha : Says p S x t A y) :
    Says p S x t (A.shiftT p S) (t*y) := by
  have he := Rep.mul_term ha 1 0 1
  simp only [one_mul,add_zero,Nat.sub_zero,mul_one,Int.cast_one,pow_one,pow_zero,
    Int.natAbs_one,Int.natCast_pow] at he
  unfold Says Code.shiftT
  rw [Int.shiftLeft_eq, pow_mul, mul_comm t]; exact he

lemma says_row (r : Coeff) : Says p S x t (row p r) (ev r x) := by
  induction r with
  | nil => exact says_zero
  | cons a _ ih => exact (says_const a).plus ih.shiftX

end Code

/-- A panel layout with a shared carry mask across all scalar tests. -/
structure Layout where
  bits : ℕ
  stride : ℕ
  bias : ℕ
  places : ℕ

structure Screen where
  radix : ℕ
  stride : ℕ
  bias : ℕ
  places : ℕ
  pad : ℕ
  mask : ℕ

def Layout.screen (L : Layout) : Screen :=
  let unit := ones L.bits L.places
  ⟨1 <<< L.bits,L.stride,L.bias,L.places,L.bias * unit,(2*L.bias-1) * unit⟩

def Screen.accepts (H : Screen) (u : Code) : Bool :=
  u.deg < H.stride && u.len ≤ H.places && u.mass + 2*H.bias < H.radix &&
    (let z := u.word + (H.pad:ℤ)
     0 ≤ z && (z.toNat &&& H.mask) == z.toNat)

def Layout.accepts (L : Layout) := L.screen.accepts

def Layout.tol (L : Layout) : ℕ := L.places*L.bias

namespace Layout
variable {L : Layout} {A : Code}

lemma accepts_iff : L.accepts A = true ↔
    A.deg < L.stride ∧ A.len ≤ L.places ∧ A.mass + 2*L.bias < 2^L.bits ∧
    Fits L.bits L.bias L.places A.word := by
  simp [accepts,screen,Screen.accepts,Fits, Nat.shiftLeft_eq, and_assoc]

lemma ok (ha : Code.Says L.bits L.stride x t A y)
    (hp : 0 < L.bits) (hg : L.accepts A = true) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    |y| ≤ L.tol := by
  obtain ⟨hs,hl,hb,hz⟩ := accepts_iff.mp hg
  rw [tol,Nat.cast_mul]
  exact Rep.bound ha hs hp hb hx ht (by omega) hz

lemma jets {f g G : ℝ → ℝ} (ha : ∀ t, Code.Says L.bits L.stride x t A (f t))
    (hp : 0 < L.bits) (hg : L.accepts A = true) (hx : |x| ≤ 1) (ht : |t| ≤ 1)
    (df : ∀ t, HasDerivAt f (g t) t) (dg : ∀ t, HasDerivAt g (G t) t) :
    |f t| ≤ L.tol ∧ |g t| ≤ (L.tol:ℝ)*L.places ∧ |G t| ≤ (L.tol:ℝ)*L.places^2 := by
  obtain ⟨hs,hl,hb,hz⟩ := accepts_iff.mp hg
  simpa only [tol,Nat.cast_mul,pow_two,mul_assoc] using
    (Rep.jet (J:=L.places) ha hs hp hb hx ht (by omega) (by omega) hz df dg)

end Layout

end Ribbon

end Newton

end ThreeBody.Space
