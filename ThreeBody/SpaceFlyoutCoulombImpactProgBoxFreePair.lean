module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeBalances
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxWitness

/-! # Two possible data with the first ten coefficients fixed -/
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
namespace Free

open Lift
variable {side : Bool} {x : Point 12}

noncomputable def datumA (x : Point 12) : Data :=
  ⟨1,x 10,x 6,0,0,x 8,x 9,x 0 + 2/9,x 0,x 4,x 2⟩

noncomputable def datumB (x : Point 12) : Data :=
  ⟨1,x 10,x 7,0,0,vB x,-x 9,x 11,x 1,x 5,x 3⟩

lemma inputA (x : Point 12) : firstInput x=input (datumA x) := by
  norm_num [firstInput,input,datumA,gravity,num,Engine.add,Engine.byNat]

lemma inputB (x : Point 12) : secondInput x=input (datumB x) := by
  norm_num [secondInput,input,datumB,vB,gA,adjusted,gravity,num,Engine.sub,Engine.mul,Engine.add,Engine.byNat]

lemma low (x : Point 12) (hn : n<10) :
    (datumA x).coefficient n=(datumB x).coefficient n := by
  interval_cases n <;> first | rfl | norm_num [Data.coefficient,Data.c6,Data.c8,Data.c9,
    datumA,datumB,vB,gA]
  ring

namespace Root
variable (j : Root side x)
include j

theorem possibleA : Possible (datumA x) := by
  have s := j.signs
  obtain ⟨h₀,_,h₂,_⟩ := j.balances
  have hcos : x 6^2 ≤ 1 := by nlinarith [s.cosine.1,s.cosine.2]
  refine ⟨one_pos,s.cusp,s.single,lt_add_of_pos_right _ (by norm_num : (0:ℝ)<2/9),
    ?_,?_,hcos,?_,?_⟩
  · simpa only [datumA,one_mul] using h₀
  · simp only [datumA,h₂,add_sub_cancel_left]
    norm_num
  · simpa [datumA] using (s.speed.trans s.slower).le
  simpa [datumA] using mul_nonneg (sub_nonneg.mpr hcos) (s.speed.trans s.slower).le

theorem possibleB : Possible (datumB x) := by
  have s := j.signs
  obtain ⟨_,h₁,_,h₃⟩ := j.balances
  have hcos : x 7^2 ≤ 1 := by nlinarith [s.cosine'.1,s.cosine'.2]
  have hp : 0 < x 1 := s.outside
  refine ⟨one_pos,s.cusp,hp,s.apart,?_,h₃,hcos,?_,?_⟩
  · simpa only [datumB,one_mul] using h₁
  · simpa [datumB] using s.speed.le
  simpa [datumB] using mul_nonneg (sub_nonneg.mpr hcos) s.speed.le

lemma fastA : (datumA x).p^2 < (datumA x).V := by
  simpa [datumA] using j.signs.speed.trans j.signs.slower

lemma fastB : (datumB x).p^2 < (datumB x).V := by
  simpa [datumB] using j.signs.speed

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
