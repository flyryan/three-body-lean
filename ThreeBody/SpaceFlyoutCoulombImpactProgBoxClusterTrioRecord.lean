module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioMass
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterOrder

/-! # Comparison of the three real contact records -/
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

namespace Trio

open Lift
variable {keep : Bool} {x : Point 15} {u v w : Event t}

/-- The three solutions have different mass spectra up to arbitrary
permutation. The first two have identical energy and full angular
momentum. The third shares whichever one of the two is specified. -/
structure Record (keep : Bool) (G : ℝ) (u v w : Event t) : Prop where
  gravity : u.m.G=G ∧ v.m.G=G ∧ w.m.G=G
  masses : largest w.m < 59/100 ∧ 59/100 < largest u.m ∧ largest u.m < 62/100 ∧
    7/10 < largest v.m
  bound : u.energy<0 ∧ v.energy<0 ∧ w.energy<0
  pair : u.energy=v.energy ∧ u.angular=v.angular ∧ 0 < ‖u.angular‖^2
  conserved : if keep then u.energy=w.energy ∧ ‖u.angular‖^2 < ‖w.angular‖^2
    else u.angular=w.angular ∧ u.energy<w.energy
  first : Jet 17 u.size t v.size t
  second : Jet 17 u.size t w.size t
  gapAB : reached (10^6) (if keep then 200 else 176) (u.row 18 - v.row 18)
  gapAC : reached (10^6) (if keep then -175 else -101) (u.row 18 - w.row 18)

namespace Root
variable (j : Root keep x) (fa : Describes (one x) u) (fb : Describes (two x) v)
  (fc : Describes (three keep x) w)
include j fa fc

lemma conserved : if keep then u.energy=w.energy ∧ ‖u.angular‖^2 < ‖w.angular‖^2
    else u.angular=w.angular ∧ u.energy<w.energy := by
  have hp := j.product.1
  rw [fa.energy,fc.energy,fa.norm_sq,fc.norm_sq,fa.angular,fc.angular]
  cases keep
  · norm_num [one,datum,three,vc,gc,Lift.energy,Lift.angular,Lift.lateral]
    linarith only [hp]
  norm_num [one,datum,three,vc,gc,Lift.energy,Lift.spin]
  constructor
  · ring
  linarith only [hp]

include fb

theorem record {G₀ : ℝ} (hg : u.m.G=G₀ ∧ v.m.G=G₀ ∧ w.m.G=G₀)
    (hμ : largest w.m < 59/100 ∧ 59/100 < largest u.m ∧ largest u.m < 62/100 ∧
      7/10 < largest v.m) : Record keep G₀ u v w := by
  have h := j.bounds
  have hg' := j.forces
  have hm := j.product
  refine ⟨hg,hμ,?_,?_,j.conserved fa fc,?_,?_,?_,?_⟩
  · rw [fa.energy,fb.energy,fc.energy]
    simp only [Lift.energy,one,two,three,datum,one_mul,mul_neg]
    exact ⟨by linarith only [h.b8,hm,hg'],by linarith only [h.b8,hm,hg'],
      by linarith only [j.speed_bound,hm,hg']⟩
  · rw [fa.energy,fb.energy,fa.norm_sq,fa.angular,fb.angular]
    exact ⟨rfl,rfl,by simp [one,datum,Lift.spin]; linarith only [h.b8]⟩
  · exact fa.matches (m:=16) fb (low_b x) (fun _ => j.evenB) rfl
  · exact fa.matches (m:=16) fc (low_c keep x) (fun _ => j.evenC) rfl
  · rw [←fa.delta fb,←ia_eq,←ib_eq]
    exact j.gapAB
  rw [←fa.delta fc,←ia_eq,←ic_eq]
  exact j.gapAC

end Root

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
