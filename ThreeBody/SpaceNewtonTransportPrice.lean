module

public import ThreeBody.SpaceNewtonTransportFee

/-! # A computable second-order bound on the error of a complete matrix step. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}

@[noinline] def sumFee (L : Law) (δ : ℚ) (b : Bundle) (z : Box) : ℚ :=
  let a := poleFee b.g
  let u := model b.g.pos b.g.poles
  ∑ j : Axis, bounds z.eq z.ev δ j * finishFee L b.g a u j (b.col j)

def quadratic (L : Law) (δ : ℚ) (g : Panel) : ℚ :=
  12 * L.total * g.dq^2 / g.gap^4 + 8 * δ * g.dq / g.gap^3

def slope (L : Law) (g : Panel) : ℚ := g.span^2 * (4 * L.total / g.gap^3)

def source (L : Law) (δ : ℚ) (b : Bundle) (z : Box) : ℚ :=
  Tight.error L 0 b.g (Tight.squares b.g) + b.g.span^2 * quadratic L δ b.g + sumFee L δ b z

def pin (z : Box) : Box := {z with eq := 0, ev := 0}

@[noinline] def proposal (L : Law) (δ : ℚ) (b : Bundle) (z : Box) : Tight.Price :=
  let C := slope L b.g
  let J := source L δ b z
  let a := b.g.qStart (pin z) + 1/b.g.scale
  let v := b.g.vStart (pin z)
  let w := J+C*a
  let j := C*v
  let l := C*(12*w+4*j)/(12-C)
  ⟨C,J,a,v,w,j,l⟩

def Legal (p : Tight.Price) : Prop :=
  0 ≤ p.slope ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧
    p.error+p.slope*p.a ≤ p.c ∧ p.slope*p.b ≤ p.d ∧
    p.slope*(p.c+p.d/3+p.e/12) ≤ p.e

instance (p : Tight.Price) : Decidable (Legal p) := by unfold Legal; infer_instance

def ceilScale (s : ℕ) (r : ℚ) : ℚ := (⌈s*r⌉:ℤ) / (s:ℚ)
def posCost (s : ℕ) (p : Tight.Price) : ℚ :=
  ceilScale s (p.a+p.b+p.c/2+p.d/6+p.e/24)
def velCost (g : Panel) (p : Tight.Price) : ℚ :=
  ceilScale g.scale ((p.b+p.c+p.d/2+p.e/6)/g.span)

lemma ceilScale_ok (hs : 0 < R) (r : ℚ) : r ≤ ceilScale R r := by
  rw [ceilScale,le_div_iff₀ (by positivity),mul_comm]
  exact Int.le_ceil _

variable {a : Tight.Price}

lemma Legal.barrier (h : Legal a) :
    Tight.Barrier a.a a.b a.c a.d a.e a.slope a.error := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  constructor <;> norm_cast

lemma pos_ok (hr : 0 < g.scale) (p : Tight.Price) :
    Tight.height p.a p.b p.c p.d p.e 1 ≤ (posCost g.scale p:ℝ) := by
  simpa only [posCost,Tight.height,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,one_pow,mul_one] using
    (Rat.cast_le (K := ℝ)).mpr
      (ceilScale_ok hr (p.a+p.b+p.c/2+p.d/6+p.e/24))

lemma vel_ok (hr : 0 < g.scale) (hs : 0 < g.span) (p : Tight.Price) :
    Tight.pace p.b p.c p.d p.e 1 ≤ |(g.span:ℝ)| * velCost g p := by
  rw [abs_of_pos (Rat.cast_pos.mpr hs),mul_comm]
  apply (div_le_iff₀ (Rat.cast_pos.mpr hs)).mp
  simpa only [velCost,Tight.pace,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,one_pow,mul_one] using
    (Rat.cast_le (K := ℝ)).mpr (ceilScale_ok hr ((p.b+p.c+p.d/2+p.e/6)/g.span))

end Transport

end Newton

end ThreeBody.Space
