module

public import ThreeBody.SpaceCertRange

/-! # A finite validator using only rational arithmetic -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

/-- The 24 root and momentum coordinates, then clock and height. -/
abbrev Vector := Coord → ℚ

structure Oracle where
  time : ℕ → ℚ
  coeff : ℕ → ℕ → Vector

structure Box where
  l : ℚ
  r : ℚ
  N : ℕ
  k : ℕ
  deriving Repr, DecidableEq

def noise (k : ℕ) : ℚ := (1/2:ℚ)^k

structure Accurate (o : Oracle) (a : ℕ → Sphere) (T : ℝ) : Prop where
  time : ∀ k, |T - (o.time k:ℝ)| ≤ (noise k:ℝ)
  coeff : ∀ k m i, |sample (a m) i - (o.coeff k m i:ℝ)| ≤ (noise k:ℝ)

noncomputable def lift (x : Vector) : Sphere := decode (fun i => (x i:ℂ))

def Box.q (b : Box) : ℚ := max |b.l| |b.r|

def Box.mid (b : Box) : ℚ := (b.l + b.r)/2

def Box.tail (b : Box) : ℚ := 3 * b.q^b.N / (1-b.q)

def Box.extra (b : Box) : ℚ := 2 * b.N * noise b.k

def Box.radius (b : Box) : ℚ := b.tail + b.extra + 3*(b.r-b.l)/(1-b.q)^2

def value (o : Oracle) (b : Box) (z : ℚ) (i : Coord) : ℚ :=
  ∑ m ∈ Finset.range b.N, z^m * o.coeff b.k m i

def midVector (o : Oracle) (b : Box) : Vector := value o b b.mid

def residual (o : Oracle) (b : Box) (z : ℚ) : ℚ :=
  value o b z (.inr 0) - o.time b.k * value o b z (.inr 1)

def margin (o : Oracle) (b : Box) : ℚ :=
  (1 + |o.time b.k|)*(b.tail + b.extra) + noise b.k

def high (o : Oracle) (b : Box) : ℚ := midVector o b (.inr 1)

/-- All calls use finitely many rational inputs. No test compares two
exact unknown reals. A passing check also budgets for errors in the
mass fractions used in the separate rational readout. -/
def check (o : Oracle) (ε : ℚ) (b : Box) : Bool :=
  decide (b.l < b.r ∧ b.q < 1 ∧ residual o b b.l + margin o b < 0 ∧
    margin o b < residual o b b.r ∧ b.radius < 1 ∧ 2*b.radius < high o b ∧
    32*b.radius + 8*noise b.k*high o b < ε * high o b ^ 3)

lemma check_iff (o : Oracle) (ε : ℚ) (b : Box) :
    check o ε b = true ↔ b.l < b.r ∧ b.q < 1 ∧ residual o b b.l + margin o b < 0 ∧
      margin o b < residual o b b.r ∧ b.radius < 1 ∧ 2*b.radius < high o b ∧
      32*b.radius + 8*noise b.k*high o b < ε * high o b ^ 3 := by
  simp only [check,decide_eq_true_eq]

end Search

end ThreeBody.Space
