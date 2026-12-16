module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxMatch

/-! # Finite checks for the coordinates and first separating coefficient -/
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
/-- Integer floors after multiplication by a common positive scale. -/
def reaches (n : ℕ) (q : ℤ) (v : Ball) : Prop :=
  q*den bits < (v.mid-v.rad)*n ∧ (v.mid+v.rad)*n < (q+1)*den bits

instance reachesDec (n : ℕ) (q : ℤ) (v : Ball) : Decidable (reaches n q v) := by
  unfold reaches
  infer_instance

def reached (n : ℕ) (q : ℤ) (x : ℝ) : Prop :=
  (q:ℝ) < x*n ∧ x*n < (q:ℝ)+1

lemma reaches_sound {q : ℤ} {x : ℝ} {v : Ball} (hv : Holds bits v x) (hc : reaches n q v) :
    reached n q x := by
  have hl : (q:ℝ)*den bits < ((v.mid:ℝ)-v.rad)*n := by exact_mod_cast hc.1
  have hu : ((v.mid:ℝ)+v.rad)*n < ((q:ℝ)+1)*den bits := by exact_mod_cast hc.2
  have h₀ := mul_lt_mul_of_pos_right hl (gap_pos bits)
  have h₁ := mul_lt_mul_of_pos_right hu (gap_pos bits)
  rw [mul_assoc,den_gap,mul_one,mul_right_comm _ (n:ℝ),sub_mul] at h₀
  rw [mul_assoc _ ((den bits):ℝ),den_gap,mul_one,mul_right_comm _ (n:ℝ),add_mul] at h₁
  unfold Holds Enclosures.read at hv
  obtain ⟨l,r⟩ := abs_le.mp hv
  refine ⟨h₀.trans_le (mul_le_mul_of_nonneg_right ?_ (by positivity)),
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) h₁⟩
  · linarith only [l]
  linarith only [r]

def floors (side : Bool) : Fin 11 → ℤ :=
  if side then
    ![585005,222775030,1805,687415,999996389,2987346,394697491,576946354,187669720,
      -44594403,687514]
  else
    ![316540,222516878,757,532459,-999998486,-1641502,417770828,577154599,189364675,
      -35482468,532511]

def lastFloor (side : Bool) : ℤ := if side then -2099150 else 1423664

def terminal {S : Type} [Engine S] (x : Fin 11 → S) :=
  halfBatch (firstInput x) 24 24 -ₚ halfBatch (secondInput x) 24 24

def Margins (j : Plan 11) (side : Bool) : Prop :=
  (∀ i, reaches (10^9) (floors side i) (j.region i)) ∧
  reaches (10^15) (lastFloor side) (terminal j.region)

instance marginDec (j : Plan 11) (side : Bool) : Decidable (Margins j side) := by
  unfold Margins
  infer_instance

/-- Full set of finite checks. -/
structure Pass (j : Plan 11) (side : Bool) : Prop where
  fits : j.Fits
  center : CenterOK j equations
  columns : ∀ k, ColumnOK j equations k
  margins : Margins j side

structure Root (side : Bool) (x : Point 11) : Prop where
  exact_eq : ∀ i, system x i=0
  coordinates : ∀ i, reached (10^9) (floors side i) (x i)
  separation : reached (10^15) (lastFloor side) (terminal x)

theorem find_root {j : Plan 11} {side : Bool} (h : Pass j side) :
    ∃ x, Root side x := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  refine ⟨x,hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_⟩
  apply reaches_sound _ h.margins.2
  exact sim_ball.minus
    (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 24≤24))
    (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 24≤24))

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
