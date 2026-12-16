module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxPlan

/-! # Transporting the value and all divided differences -/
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
/-- A program polymorphic in the enclosure arithmetic and a proof
that its output transports every relation preserved by the primitives. -/
structure Circuit (d₀ m : ℕ) where
  run : {S : Type} → [Engine S] → (Fin d₀ → S) → Fin m → S
  sound : ∀ {S T : Type} [Engine S] [Engine T] {R : S → T → Prop}, Sim R →
    ∀ (x : Fin d₀ → S) (y : Fin d₀ → T), (∀ i, R (x i) (y i)) →
      ∀ i, R (run x i) (run y i)

variable {d₀ m : ℕ} (j : Plan d₀) (P₀ : Circuit d₀ m)

lemma Circuit.apply {S K : Type} [Engine S] (x : K → Fin d₀ → S) (i : Fin m) :
    P₀.run (fun a b => x b a) i = fun b => P₀.run (x b) i := by
  funext b
  exact P₀.sound (evaluate b) _ (x b) (fun _ => rfl) i

lemma Circuit.box {u₀ : Point d₀} (h : ∀ i, Holds bits (j.region i) (u₀ i))
    (i : Fin m) : Holds bits (P₀.run j.region i) (P₀.run u₀ i) :=
  P₀.sound sim_ball j.region u₀ h i

lemma Circuit.center (i : Fin m) :
    Holds bits (P₀.run j.start i) (P₀.run (j.move 0) i) :=
  P₀.sound sim_ball j.start _ j.starts i

lemma Circuit.trace (h : j.Fits) (i : Fin m) :
    Tracks j.radius (fun k => P₀.run (j.column k) i) (fun x => P₀.run (j.move x) i) := by
  rw [←P₀.apply j.column,←P₀.apply j.move]
  exact P₀.sound (secants j.radius) _ _ (j.track h) i

/-- The maximum absolute value in binary units. -/
def cap (a : Ball) : ℤ := |a.mid| + a.rad

theorem cap_upper {x : ℝ} {a : Ball} (h : Holds bits a x) :
    |x| ≤ read bits (cap a) := by
  rw [cap,read_add,read_abs]
  linarith only [abs_sub_abs_le_abs_sub x (read bits a.mid),show |x-read bits a.mid| ≤ _ from h]

theorem small_cap {x : ℝ} {a : Ball} {b : ℤ} {m : ℕ} (hm : 0<m)
    (h : Holds bits a x) (h₁ : (m:ℤ)*cap a ≤ b) :
    |x| ≤ read bits b / m := by
  have h₂ := read_mono bits h₁
  rw [mul_comm,scaled] at h₂
  exact (cap_upper h).trans ((le_div_iff₀ (by positivity : (0:ℝ)<m)).mpr h₂)

def positive (a : Ball) : Prop := a.rad < a.mid

instance positiveDec (a : Ball) : Decidable (positive a) :=
  inferInstanceAs (Decidable (a.rad < a.mid))

lemma pos_of_check {x : ℝ} {a : Ball} (h : Holds bits a x) (hp : positive a) :
    0 < x := by
  have hl : (a.rad:ℝ) < a.mid := by exact_mod_cast show a.rad < a.mid from hp
  unfold Holds Enclosures.read at h
  linarith only [(abs_le.mp h).1,mul_lt_mul_of_pos_right hl (gap_pos bits)]

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
