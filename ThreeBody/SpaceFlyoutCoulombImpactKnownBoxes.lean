module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownNarrow

/-! # A closed bisection certificate with 291 leaves -/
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

namespace Narrow

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem box7 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨0,4398046511104⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.y (.z .leaf (.y .leaf (.z .leaf .leaf))) (.y (.y .leaf .leaf) (.z .leaf .leaf))) ?_
  decide +kernel

theorem box9 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨0,2199023255552⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.z (.y .leaf (.y (.x .leaf .leaf) (.z .leaf .leaf))) (.x (.y .leaf (.y (.x .leaf (.x .leaf (.y
    .leaf .leaf))) (.z .leaf .leaf))) (.y (.z .leaf .leaf) (.y .leaf (.z .leaf .leaf))))) ?_
  decide +kernel

theorem box10 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,4398046511104⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.y (.z (.z .leaf (.x .leaf .leaf)) (.z (.y .leaf .leaf) (.y (.x .leaf (.x .leaf .leaf)) .leaf)))
    (.x (.y (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.z .leaf .leaf)) .leaf) .leaf)) ?_
  decide +kernel

theorem box13 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.x (.y .leaf (.y (.z .leaf .leaf) .leaf)) (.y (.x (.x .leaf (.z .leaf (.y .leaf (.y .leaf
    .leaf)))) (.z .leaf (.y .leaf .leaf))) (.z (.x (.z .leaf .leaf) (.y .leaf .leaf)) (.z .leaf
    .leaf)))) ?_
  decide +kernel

theorem box15 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,1099511627776⟩ ⟨39582418599936,52776558133248⟩ := by
  refine Band.checked
    (.y (.x .leaf (.x (.z .leaf (.y .leaf .leaf)) .leaf)) (.z (.z .leaf (.y .leaf .leaf)) (.x (.x
    .leaf (.z (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.z .leaf .leaf) .leaf)))) ?_
  decide +kernel

theorem box16 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨39582418599936,52776558133248⟩ := by
  refine Band.checked
    (.z (.y (.z .leaf .leaf) (.x .leaf (.x (.z .leaf .leaf) .leaf))) (.x (.y (.z .leaf (.y .leaf
    .leaf)) (.z .leaf .leaf)) (.x (.y (.z .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

theorem box17 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨2199023255552,4398046511104⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.x (.z (.y (.z .leaf .leaf) .leaf) (.y (.z .leaf (.z .leaf (.x .leaf .leaf))) (.x (.z .leaf
    .leaf) .leaf))) (.z (.x (.y (.y (.z .leaf .leaf) .leaf) (.z (.y .leaf .leaf) .leaf)) (.y .leaf
    (.z .leaf .leaf))) .leaf)) ?_
  decide +kernel

theorem box18 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨4398046511104,8796093022208⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.x (.z (.y (.x .leaf (.z .leaf (.y .leaf .leaf))) .leaf) (.y (.x (.z .leaf (.y (.x .leaf .leaf)
    .leaf)) (.y (.z .leaf .leaf) .leaf)) .leaf)) (.z .leaf (.y (.z .leaf (.y .leaf .leaf)) .leaf))) ?_
  decide +kernel

theorem box19 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨0,8796093022208⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.y (.y (.y (.z (.z .leaf (.z .leaf .leaf)) (.y (.z .leaf .leaf) (.y (.z .leaf .leaf) (.z .leaf
    .leaf)))) (.x (.z (.z .leaf .leaf) (.z (.z .leaf .leaf) .leaf)) .leaf)) (.x (.x (.y (.z (.z
    .leaf .leaf) (.z (.y .leaf .leaf) .leaf)) .leaf) .leaf) .leaf)) .leaf) ?_
  decide +kernel

theorem box26 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨0,1099511627776⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.z (.x (.y .leaf (.x (.z .leaf (.z .leaf .leaf)) (.z (.x .leaf (.z .leaf .leaf)) .leaf))) (.y
    (.z (.x .leaf .leaf) .leaf) (.y .leaf .leaf))) (.y .leaf .leaf)) ?_
  decide +kernel

theorem box27 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨0,1099511627776⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.x (.z (.z (.y (.x .leaf .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)) (.z (.z .leaf .leaf) (.z
    .leaf .leaf))) (.y (.z .leaf (.x (.z (.y .leaf .leaf) (.x (.z .leaf .leaf) .leaf)) .leaf))
    .leaf)) ?_
  decide +kernel

theorem box28 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨0,1099511627776⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

theorem box29 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,1099511627776⟩ ⟨79164837199872,105553116266496⟩ := by
  refine Band.checked
    (.z (.x (.x .leaf (.z (.y (.x (.y (.y .leaf .leaf) .leaf) (.x (.z (.z .leaf .leaf) (.z .leaf
    .leaf)) .leaf)) .leaf) .leaf)) .leaf) .leaf) ?_
  decide +kernel

theorem box30 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨1099511627776,2199023255552⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.x (.x (.z (.z (.y (.z (.y (.x (.x .leaf .leaf) .leaf) .leaf) .leaf) (.y .leaf .leaf)) (.y .leaf
    .leaf)) (.x .leaf .leaf)) .leaf) .leaf) ?_
  decide +kernel

theorem box31 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨2199023255552,4398046511104⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.x (.x (.z (.x (.z (.y (.y (.z .leaf .leaf) (.x .leaf .leaf)) (.x (.y (.z .leaf .leaf) (.x .leaf
    .leaf)) .leaf)) (.x (.y .leaf (.x .leaf .leaf)) .leaf)) .leaf) (.x (.x (.y .leaf .leaf) .leaf)
    .leaf)) .leaf) .leaf) ?_
  decide +kernel

theorem box36 : Band.Clear test
    ⟨0,1099511627776⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,79164837199872⟩ := by
  refine Band.checked
    (.x (.z (.y (.y (.z .leaf (.y .leaf .leaf)) (.z .leaf (.y .leaf .leaf))) (.y (.z .leaf .leaf)
    .leaf)) (.x (.x (.y (.y (.x .leaf .leaf) (.y .leaf .leaf)) (.y (.y (.x .leaf .leaf) (.z .leaf
    .leaf)) (.z .leaf (.y .leaf .leaf)))) .leaf) .leaf)) .leaf) ?_
  decide +kernel

theorem box37 : Band.Clear test
    ⟨0,1099511627776⟩ ⟨4398046511104,8796093022208⟩ ⟨79164837199872,105553116266496⟩ := by
  refine Band.checked
    (.x (.x (.y (.z (.y .leaf .leaf) .leaf) (.z (.y (.y .leaf .leaf) (.y .leaf (.x (.x .leaf .leaf)
    .leaf))) .leaf)) .leaf) .leaf) ?_
  decide +kernel

theorem box38 : Band.Clear test
    ⟨1099511627776,2199023255552⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box39 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box40 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box41 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨8796093022208,17592186044416⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.z .leaf (.x (.x (.z .leaf (.y (.x (.z (.y (.y (.z .leaf (.x (.y .leaf .leaf) .leaf)) .leaf)
    .leaf) (.z (.y (.y .leaf (.y .leaf .leaf)) .leaf) .leaf)) .leaf) .leaf)) (.z .leaf .leaf)) (.x
    .leaf .leaf))) ?_
  decide +kernel

theorem box8 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨0,4398046511104⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinY
  · exact box9
  exact box10

theorem box6 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,4398046511104⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinX
  · exact box7
  exact box8

theorem box14 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨39582418599936,52776558133248⟩ := by
  apply Band.joinY
  · exact box15
  exact box16

theorem box12 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinZ
  · exact box13
  exact box14

theorem box11 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,4398046511104⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinY
  · exact box12
  exact box17

theorem box5 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,4398046511104⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinZ
  · exact box6
  exact box11

theorem box4 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,8796093022208⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinY
  · exact box5
  exact box18

theorem box3 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,8796093022208⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinX
  · exact box4
  exact box19

theorem box25 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,1099511627776⟩ ⟨52776558133248,79164837199872⟩ := by
  apply Band.joinX
  · exact box26
  exact box27

theorem box24 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,1099511627776⟩ ⟨52776558133248,79164837199872⟩ := by
  apply Band.joinX
  · exact box25
  exact box28

theorem box23 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,1099511627776⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinZ
  · exact box24
  exact box29

theorem box22 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,2199023255552⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinY
  · exact box23
  exact box30

theorem box21 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,4398046511104⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinY
  · exact box22
  exact box31

theorem box35 : Band.Clear test
    ⟨0,1099511627776⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinZ
  · exact box36
  exact box37

theorem box34 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinX
  · exact box35
  exact box38

theorem box33 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinX
  · exact box34
  exact box39

theorem box32 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨4398046511104,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinX
  · exact box33
  exact box40

theorem box20 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,8796093022208⟩ ⟨52776558133248,105553116266496⟩ := by
  apply Band.joinY
  · exact box21
  exact box32

theorem box2 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,8796093022208⟩ ⟨0,105553116266496⟩ := by
  apply Band.joinZ
  · exact box3
  exact box20

theorem box1 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,17592186044416⟩ ⟨0,105553116266496⟩ := by
  apply Band.joinY
  · exact box2
  exact box41

end Narrow

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
