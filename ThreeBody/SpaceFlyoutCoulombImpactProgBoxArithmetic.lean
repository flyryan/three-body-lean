module

public import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical
public import ThreeBody.SpatialProduct

/-! # Dyadic arithmetic for a finite polynomial root certificate -/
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
/-- Integer midpoints and radii are in units of 2^(-320). -/
def bits : ℕ := 320

def integer (k : ℕ) : Ball := ⟨(k:ℤ)*den bits,0⟩
def reciprocal (k : ℕ) : Ball :=
  if k=0 then integer 0 else ⟨den bits / k,1⟩
def divide (u : Ball) (k : ℕ) : Ball := times bits u (reciprocal k)

lemma scaled (i : ℤ) (n : ℕ) : read bits (i*n)=read bits i*(n:ℝ) := by
  simp [Enclosures.read]
  ring

lemma contains_num (k : ℕ) : Holds bits (integer k) k := by
  unfold Holds integer
  simp [Enclosures.read,mul_assoc,den_gap]

lemma contains_inv (k : ℕ) : Holds bits (reciprocal k) (1/k) := by
  by_cases hk : k=0
  · subst k
    simpa only [reciprocal,ite_true,Nat.cast_zero,div_zero] using contains_num 0
  have hp : 0<(k:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hq : 0<(k:ℝ) := by positivity
  have hl := read_mono bits (Int.ediv_mul_le (den bits) hp.ne')
  have hu := read_mono bits (Int.lt_ediv_add_one_mul_self (den bits) hp).le
  rw [scaled,read_den,←le_div_iff₀ hq] at hl
  rw [scaled,read_add,read_den,←div_le_iff₀ hq] at hu
  rw [reciprocal,ite_eq_right hk,Holds]
  exact (abs_of_nonneg (sub_nonneg.mpr hl)).trans_le (by linarith only [hu])

lemma mul {a b : Ball} {x y : ℝ} (h : Holds bits a x) (k : Holds bits b y) :
    Holds bits (times bits a b) (x*y) := (h.product k).shorten

lemma div {a : Ball} {x : ℝ} (h : Holds bits a x) (n : ℕ) :
    Holds bits (divide a n) (x/n) := by
  simpa only [divide,←mul_div_assoc,mul_one] using mul h (contains_inv n)

scoped instance ballEngine : Engine Ball where
  num := integer
  add := plus
  sub := minus
  mul := times bits
  byNat := divide

theorem sim_ball : Sim (Holds bits) where
  nat := contains_num
  plus := Holds.add
  minus := Holds.sub
  times := mul
  by_nat n h := div h n

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
