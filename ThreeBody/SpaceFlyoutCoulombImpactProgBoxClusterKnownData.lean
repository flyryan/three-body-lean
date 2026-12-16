module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownDigits

/-! # Physical feasibility with opposite inner energies -/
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
namespace Cluster

namespace Known

open Lift
variable {x : Point 6}

noncomputable def one (x : Point 6) : Data :=
  datum (x 0) (2419/10000) (-9/50) (x 2) (x 4) (x 5) (x 0+2/9) (x 1)

noncomputable def two (x : Point 6) : Data :=
  datum (x 0) (2419/10000) (-9/50) (x 3) (x 4+2*x 1*x 5) (-x 5) (x 0+2/9) (x 1)

lemma lead_input (x : Point 6) : lead x=input (one x) := by
  norm_num [lead,node,input,one,datum,num,Engine.sub,Engine.add,Engine.byNat]

lemma follow_input (x : Point 6) : follow x=input (two x) := by
  norm_num [follow,node,input,two,datum,num,Engine.sub,Engine.add,Engine.mul,Engine.byNat]

lemma low_eq (x : Point 6) (hn : n<10) :
    (one x).coefficient n=(two x).coefficient n := by
  interval_cases n <;> first | rfl | norm_num [Data.coefficient,Data.c6,Data.c8,Data.c9,
    one,two,datum]
  ring

structure Bounds (x : Point 6) : Prop where
  single : 13170/1000 < x 0 ∧ x 0 < 13171/1000
  cusp : 245/1000 < x 1 ∧ x 1 < 246/1000
  u : 16/100 < x 2 ∧ x 2 < 17/100
  z : -2/100 < x 3 ∧ x 3 < -1/100
  speed : 869/100 < x 4 ∧ x 4 < 870/100
  shift : 157/100 < x 5 ∧ x 5 < 158/100

theorem Root.bounds (j : Root x) : Bounds x := by
  have d₀ := j.coordinates 0
  have d₁ := j.coordinates 1
  have d₂ := j.coordinates 2
  have d₃ := j.coordinates 3
  have d₄ := j.coordinates 4
  have d₅ := j.coordinates 5
  norm_num [reached,floors,Matrix.cons_val] at d₀ d₁ d₂ d₃ d₄ d₅
  constructor <;> constructor <;> linarith only [d₀,d₁,d₂,d₃,d₄,d₅]

namespace Root
variable (j : Root x)
include j

theorem signs : 0<x 0 ∧ 0<x 1 ∧ 0<x 4 ∧ 0<x 5 := by
  have s := j.bounds
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [s.single,s.cusp,s.speed,s.shift]

lemma relation : (x 0+2/9)*(2419/10000) = x 1*x 0 := by
  have hb := j.exact_eq 0
  rw [system,ite_eq_left rfl,lead_input] at hb
  apply sub_eq_zero.mp
  simpa only [balance,input,one,datum,Engine.sub,Engine.mul] using hb

theorem allowed : Possible (one x) ∧ Possible (two x) := by
  have s := j.bounds
  obtain ⟨h₀,h₁,h₄,h₅⟩ := j.signs
  have h₂ : x 2^2 ≤ 1 := by nlinarith [s.u.1,s.u.2]
  have h₃ : x 3^2 ≤ 1 := by nlinarith [s.z.1,s.z.2]
  constructor
  · refine ⟨one_pos,h₁,h₀,lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2/9),
      ?_,?_,h₂,?_,?_⟩
    · simpa only [one,datum,one_mul] using j.relation
    · norm_num [one,datum]
    · simpa [one,datum] using h₄.le
    simpa [one,datum] using mul_nonneg (sub_nonneg.mpr h₂) h₄.le
  have hp : 0<x 4+2*x 1*x 5 := by positivity
  refine ⟨one_pos,h₁,h₀,lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2/9),
    ?_,?_,h₃,?_,?_⟩
  · simpa only [two,datum,one_mul] using j.relation
  · norm_num [two,datum]
  · simpa [two,datum] using hp.le
  simpa [two,datum] using mul_nonneg (sub_nonneg.mpr h₃) hp.le

end Root

end Known

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
