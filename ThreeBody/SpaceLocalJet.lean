module

public import ThreeBody.SpaceLocalCut

/-! # Dyadic polynomial enclosures with one scalar remainder per coordinate -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

/-- All central coefficients and radii are in units of 2 to the power
minus bits. Keep determines the maximum number of retained terms.
Growth is the exponent of the moving radius on the unit interval. -/
structure Config where
  bits : ℕ
  keep : ℕ
  growth : ℕ
  deriving Repr, DecidableEq

structure Jet where
  p : Coeff
  rad : ℕ
  deriving Repr, DecidableEq

def Inside (C : Config) (x : ℝ) (a : Jet) (y : ℝ) :=
  |unit C.bits * y - ev a.p x| ≤ a.rad * weight C.growth x

def literal (C : Config) (q : ℚ) : Jet :=
  ⟨[⌊q * 2^C.bits⌋],1⟩

def combine (a b : Jet) : Jet := ⟨plus a.p b.p,a.rad+b.rad⟩

def difference (a b : Jet) : Jet := ⟨minus a.p b.p,a.rad+b.rad⟩

def productCost (C : Config) (a b : Jet) :=
  a.rad * cost b.p + cost a.p * b.rad + (a.rad * b.rad) * 2^C.growth

def product (C : Config) (a b : Jet) : Jet :=
  let p := convolution a.p b.p
  ⟨down C.bits (p.take C.keep),
    up C.bits (cost (p.drop C.keep) + productCost C a b) + C.keep⟩

def ops (C : Config) : Ops Jet := ⟨literal C,combine,difference,product C⟩

variable {C : Config} {a b : Jet}

lemma floor_literal (q : ℚ) (k : ℕ) :
    |unit k * q - (⌊q * 2^k⌋:ℤ)| ≤ (1:ℝ) := by
  have h₁ := Rat.cast_le (K := ℝ) |>.mpr (Int.floor_le (q*2^k))
  have h₂ := Rat.cast_lt (K := ℝ) |>.mpr (Int.lt_floor_add_one (q*2^k))
  push_cast at h₁ h₂
  rw [unit,abs_le]
  constructor <;> linarith

lemma inside_literal (C : Config) (hx : x ∈ Icc (0:ℝ) 1) (q : ℚ) :
    Inside C x (literal C q) q := by
  simp only [Inside,literal,ev,mul_zero,add_zero,Nat.cast_one,one_mul]
  exact (floor_literal q _).trans (weight_bounds _ hx).1

lemma Inside.combine (ha : Inside C x a y) (hb : Inside C x b z) :
    Inside C x (Local.combine a b) (y+z) := by
  simp only [Inside,Local.combine,plus_ev,Nat.cast_add,mul_add,add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma Inside.difference (ha : Inside C x a y) (hb : Inside C x b z) :
    Inside C x (Local.difference a b) (y-z) := by
  simp only [Inside,Local.difference,minus_ev,Nat.cast_add,mul_sub,add_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

lemma envelope_product {p q u v d w a b r s : ℝ}
    (ha : |p| ≤ a) (hb : |q| ≤ b) (hu : |u-p| ≤ r*w) (hv : |v-q| ≤ s*w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 0 ≤ w) (hd : w ≤ d) :
    |u*v-p*q| ≤ (r*b+a*s+r*s*d)*w := by
  have hu' := mul_le_mul hu hb (abs_nonneg _) (mul_nonneg hr hw)
  have hv' := mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₁ := mul_le_mul hu hv (abs_nonneg _) (mul_nonneg hr hw)
  have h₂ := mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg hr hs) hw)
  rw [show u*v-p*q=(u-p)*q+p*(v-q)+(u-p)*(v-q) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [hu',hv',h₁,h₂]

lemma Inside.raw_product (hx : x ∈ Icc (0:ℝ) 1) (ha : Inside C x a y)
    (hb : Inside C x b z) :
    |unit C.bits * y * (unit C.bits * z) - ev (convolution a.p b.p) x| ≤
      productCost C a b * weight C.growth x := by
  rw [convolution_ev,productCost]
  push_cast
  exact envelope_product (ev_bound _ hx) (ev_bound _ hx) ha hb (by positivity)
    (by positivity) (zero_le_one.trans (weight_bounds _ hx).1) (weight_bounds _ hx).2

end Local

end ThreeBody.Space
