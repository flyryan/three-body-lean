module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownFrame

/-! # Integer interval arithmetic for contact comparisons -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Resolution

/-- Closed dyadic endpoints, with an empty interval allowed. All the
bounds in this section are proved with 48 fractional bits. -/
structure Band where
  lo : ℤ
  hi : ℤ

namespace Band

def unit : ℤ := 2^48

def point (k : ℤ) : Band := ⟨k*unit,k*unit⟩
def plus (x y : Band) : Band := ⟨x.lo+y.lo,x.hi+y.hi⟩
def minus (x y : Band) : Band := ⟨x.lo-y.hi,x.hi-y.lo⟩
def neg (x : Band) : Band := ⟨-x.hi,-x.lo⟩
def times (x y : Band) : Band :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  ⟨min (min a b) (min c d) / unit,
   -((-max (max a b) (max c d)) / unit)⟩
def invPos (y : Band) : Band := ⟨unit^2/y.hi, -((-unit^2)/y.lo)⟩
def clip (x : Band) : Band := ⟨max x.lo 0,min x.hi unit⟩
def lower (x : Band) : Band := ⟨x.lo,(x.lo+x.hi)/2⟩
def upper (x : Band) : Band := ⟨(x.lo+x.hi)/2,x.hi⟩

instance {i : ℕ} : OfNat Band i := ⟨point i⟩
instance : Add Band := ⟨plus⟩
instance : Sub Band := ⟨minus⟩
instance : Neg Band := ⟨neg⟩
instance : Mul Band := ⟨times⟩
instance : Div Band := ⟨fun u v => u*v.invPos⟩

def contains (x : Band) (a : ℝ) : Prop :=
  (x.lo:ℝ) ≤ a*unit ∧ a*unit ≤ (x.hi:ℝ)

variable {x₀ y₀ : Band} {d₀ d₁ : ℝ}

theorem unit_pos : (0:ℝ)<unit := by norm_num [unit]

theorem nat (i : ℕ) : contains (point i) (i:ℝ) := by
  simp [contains,point]

theorem num (i : ℕ) [i.AtLeastTwo] : contains (OfNat.ofNat i) (OfNat.ofNat i) := by
  rw [← Nat.cast_ofNat]
  exact nat i

theorem zero : contains 0 0 := by
  change (point (0:ℕ)).contains _
  rw [← Nat.cast_zero (R:=ℝ)]
  exact nat 0
theorem one : contains 1 1 := by
  change (point (1:ℕ)).contains _
  rw [← Nat.cast_one (R:=ℝ)]
  exact nat 1

theorem add (h₀ : x₀.contains d₀) (h₁ : y₀.contains d₁) :
    (x₀+y₀).contains (d₀+d₁) := by
  change contains (plus x₀ y₀) _
  simp only [contains,plus,Int.cast_add,add_mul]
  exact ⟨add_le_add h₀.1 h₁.1,add_le_add h₀.2 h₁.2⟩

theorem sub (h₀ : x₀.contains d₀) (h₁ : y₀.contains d₁) :
    (x₀-y₀).contains (d₀-d₁) := by
  change contains (minus x₀ y₀) _
  simp only [contains,minus,Int.cast_sub,sub_mul]
  exact ⟨sub_le_sub h₀.1 h₁.2,sub_le_sub h₀.2 h₁.1⟩

theorem negative (h₀ : x₀.contains d₀) : (-x₀).contains (-d₀) := by
  change contains (neg x₀) _
  simp only [contains,neg,Int.cast_neg,neg_mul]
  exact ⟨neg_le_neg h₀.2,neg_le_neg h₀.1⟩

theorem intersect (h₀ : x₀.contains d₀) (h : d₀ ∈ Icc (0:ℝ) 1) :
    x₀.clip.contains d₀ := by
  simp only [contains,clip,Int.cast_max,Int.cast_min,Int.cast_zero,max_le_iff,le_min_iff]
  exact ⟨⟨h₀.1,mul_nonneg h.1 unit_pos.le⟩,h₀.2,mul_le_of_le_one_left unit_pos.le h.2⟩

theorem cut (h₀ : x₀.contains d₀) : x₀.lower.contains d₀ ∨ x₀.upper.contains d₀ := by
  rcases le_total (d₀*unit) (((x₀.lo+x₀.hi)/2:ℤ):ℝ) with h|h
  · exact Or.inl ⟨h₀.1,h⟩
  exact Or.inr ⟨h,h₀.2⟩

end Band

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
