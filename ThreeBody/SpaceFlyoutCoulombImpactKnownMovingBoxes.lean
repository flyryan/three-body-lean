module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownMoving

/-! # Full closed check of the moving case in 475 boxes -/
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

namespace Narrow.Moving

set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem box8 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,1099511627776⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.x .leaf (.x .leaf .leaf)) ?_
  decide +kernel

theorem box10 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨0,13194139533312⟩ := by
  refine Band.checked
    (.x .leaf (.y (.x .leaf .leaf) (.x (.z .leaf (.z .leaf (.z .leaf .leaf))) (.y .leaf (.y .leaf
    .leaf))))) ?_
  decide +kernel

theorem box12 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨1099511627776,2199023255552⟩ ⟨13194139533312,26388279066624⟩ := by
  refine Band.checked
    (.z .leaf .leaf) ?_
  decide +kernel

theorem box14 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1099511627776,1649267441664⟩ ⟨13194139533312,26388279066624⟩ := by
  refine Band.checked
    (.x (.x .leaf (.x .leaf (.y .leaf .leaf))) .leaf) ?_
  decide +kernel

theorem box16 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1649267441664,2199023255552⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.x (.x .leaf (.x (.x (.z .leaf .leaf) (.y .leaf (.z .leaf (.x (.z .leaf .leaf) (.y .leaf (.z
    .leaf (.x (.y .leaf .leaf) (.y .leaf .leaf)))))))) (.y .leaf (.y (.z .leaf .leaf) (.x (.y (.z
    .leaf .leaf) (.z .leaf .leaf)) .leaf))))) .leaf) ?_
  decide +kernel

theorem box19 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1649267441664,1924145348608⟩ ⟨19791209299968,26388279066624⟩ := by
  refine Band.checked
    (.x .leaf (.z (.x .leaf .leaf) (.x (.y .leaf (.z .leaf (.x .leaf (.y .leaf .leaf)))) .leaf))) ?_
  decide +kernel

theorem box21 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1924145348608,2199023255552⟩ ⟨19791209299968,23089744183296⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.x (.x .leaf (.y .leaf (.x (.z .leaf .leaf) .leaf))) .leaf) (.z (.x (.x
    (.z .leaf (.z .leaf .leaf)) (.y .leaf .leaf)) .leaf) (.y (.z .leaf .leaf) (.y .leaf .leaf))))) ?_
  decide +kernel

theorem box22 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1924145348608,2199023255552⟩ ⟨23089744183296,26388279066624⟩ := by
  refine Band.checked
    (.x (.y (.x .leaf (.y .leaf .leaf)) .leaf) (.y (.y (.x (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf
    .leaf)) .leaf) (.z (.x (.z (.x .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y .leaf .leaf))) (.z (.y
    (.z .leaf .leaf) (.y .leaf .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf))))) ?_
  decide +kernel

theorem box23 : Band.Clear test
    ⟨3298534883328,4398046511104⟩ ⟨1649267441664,2199023255552⟩ ⟨19791209299968,26388279066624⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box24 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨0,2199023255552⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box27 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,1099511627776⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.x (.y .leaf (.z .leaf .leaf)) (.y (.z (.x .leaf .leaf) (.x (.y .leaf (.z .leaf .leaf)) .leaf))
    (.z (.x (.x .leaf (.y .leaf (.z .leaf .leaf))) .leaf) (.x (.y (.z .leaf .leaf) (.z .leaf
    .leaf)) .leaf)))) ?_
  decide +kernel

theorem box29 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.y (.y .leaf .leaf) (.y .leaf .leaf)) ?_
  decide +kernel

theorem box32 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1099511627776,1649267441664⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.x (.y (.z .leaf (.z .leaf (.x .leaf .leaf))) (.z (.x .leaf (.y .leaf (.z .leaf .leaf))) (.x
    .leaf (.y .leaf .leaf)))) (.z (.x (.y .leaf (.x (.z .leaf (.y .leaf .leaf)) (.y .leaf .leaf)))
    (.y .leaf .leaf)) (.y (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.z .leaf .leaf) (.z .leaf
    .leaf))) ?_
  decide +kernel

theorem box35 : Band.Clear test
    ⟨2199023255552,2748779069440⟩ ⟨1649267441664,2199023255552⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.y (.z (.x .leaf (.z (.x (.y .leaf .leaf) (.y .leaf (.z (.y .leaf .leaf) (.x .leaf .leaf)))) (.y
    (.x .leaf .leaf) (.y .leaf .leaf)))) (.x .leaf (.y .leaf (.z .leaf .leaf)))) (.z (.x .leaf (.y
    (.y (.y (.z .leaf .leaf) (.z .leaf .leaf)) (.z .leaf .leaf)) (.z .leaf .leaf))) (.x .leaf (.y
    .leaf .leaf)))) ?_
  decide +kernel

theorem box36 : Band.Clear test
    ⟨2748779069440,3298534883328⟩ ⟨1649267441664,2199023255552⟩ ⟨26388279066624,39582418599936⟩ := by
  refine Band.checked
    (.y (.z (.y (.x (.z (.x (.y .leaf .leaf) .leaf) .leaf) .leaf) (.z (.x (.y .leaf .leaf) .leaf)
    .leaf)) (.y .leaf .leaf)) (.z (.y (.z (.y (.y .leaf .leaf) (.z .leaf .leaf)) .leaf) (.z (.y (.z
    .leaf .leaf) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

theorem box37 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1649267441664,2199023255552⟩ ⟨39582418599936,52776558133248⟩ := by
  refine Band.checked
    (.z (.z .leaf .leaf) .leaf) ?_
  decide +kernel

theorem box38 : Band.Clear test
    ⟨3298534883328,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.z (.y .leaf (.y .leaf .leaf)) .leaf) ?_
  decide +kernel

theorem box39 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨0,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    .leaf ?_
  decide +kernel

theorem box44 : Band.Clear test
    ⟨0,2199023255552⟩ ⟨2199023255552,3298534883328⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.y .leaf .leaf) ?_
  decide +kernel

theorem box49 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,2748779069440⟩ ⟨0,6597069766656⟩ := by
  refine Band.checked
    (.y (.x .leaf (.z (.x .leaf (.y .leaf .leaf)) (.y .leaf (.y .leaf .leaf)))) (.y (.z .leaf (.x
    .leaf .leaf)) (.z .leaf .leaf))) ?_
  decide +kernel

theorem box50 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,2748779069440⟩ ⟨6597069766656,13194139533312⟩ := by
  refine Band.checked
    (.y (.z (.x .leaf (.y (.x .leaf (.x .leaf (.x .leaf .leaf))) (.z .leaf .leaf))) (.x .leaf (.y (.x
    .leaf (.x (.x .leaf (.y .leaf (.z .leaf .leaf))) .leaf)) (.z .leaf .leaf)))) (.z (.x .leaf (.y
    (.x .leaf .leaf) .leaf)) (.y (.z .leaf .leaf) (.z .leaf .leaf)))) ?_
  decide +kernel

theorem box51 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2748779069440,3298534883328⟩ ⟨0,13194139533312⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.x (.z (.y .leaf .leaf) (.y (.y .leaf .leaf) .leaf)) (.x (.y (.z .leaf
    (.x (.y (.z .leaf .leaf) .leaf) (.x .leaf .leaf))) .leaf) .leaf)) .leaf)) ?_
  decide +kernel

theorem box52 : Band.Clear test
    ⟨3298534883328,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨0,13194139533312⟩ := by
  refine Band.checked
    (.y (.y (.y (.z .leaf .leaf) (.z (.y .leaf (.z .leaf .leaf)) .leaf)) (.x (.y (.z (.x (.y (.z
    .leaf .leaf) .leaf) .leaf) (.y .leaf (.z .leaf .leaf))) (.z .leaf (.y (.z .leaf .leaf) .leaf)))
    .leaf)) .leaf) ?_
  decide +kernel

theorem box57 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,2473901162496⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.z (.x .leaf (.y (.y (.x .leaf (.x (.x (.z .leaf .leaf) .leaf) .leaf)) (.z .leaf .leaf)) (.z
    .leaf .leaf))) (.y (.x .leaf (.y (.z .leaf .leaf) (.z .leaf .leaf))) (.x .leaf (.x (.z .leaf
    .leaf) (.z .leaf .leaf))))) ?_
  decide +kernel

theorem box58 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2473901162496,2748779069440⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.x .leaf (.x (.z (.y (.y .leaf .leaf) (.x .leaf .leaf)) (.x (.y .leaf .leaf) (.y (.z .leaf
    .leaf) .leaf))) (.z (.x (.z .leaf .leaf) .leaf) .leaf))) ?_
  decide +kernel

theorem box59 : Band.Clear test
    ⟨3298534883328,4398046511104⟩ ⟨2199023255552,2748779069440⟩ ⟨13194139533312,19791209299968⟩ := by
  refine Band.checked
    (.x (.x (.y .leaf .leaf) .leaf) .leaf) ?_
  decide +kernel

theorem box60 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,2748779069440⟩ ⟨19791209299968,26388279066624⟩ := by
  refine Band.checked
    (.x (.y (.x (.y .leaf .leaf) (.y (.z (.y (.z .leaf (.x .leaf .leaf)) (.z .leaf .leaf)) (.x (.x
    (.x (.z .leaf .leaf) (.z (.x (.y .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) (.x (.z (.z (.x (.y
    .leaf .leaf) .leaf) (.z .leaf .leaf)) .leaf) .leaf))) (.x .leaf (.z .leaf .leaf))) (.x .leaf
    .leaf)) ?_
  decide +kernel

theorem box61 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2748779069440,3298534883328⟩ ⟨13194139533312,26388279066624⟩ := by
  refine Band.checked
    (.x (.z (.x (.y .leaf .leaf) (.y (.z (.x .leaf (.y .leaf .leaf)) .leaf) (.x (.z .leaf .leaf)
    .leaf))) (.x (.x .leaf .leaf) .leaf)) (.x (.y (.z (.x (.z .leaf .leaf) .leaf) .leaf) .leaf)
    .leaf)) ?_
  decide +kernel

theorem box62 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨3298534883328,4398046511104⟩ ⟨0,26388279066624⟩ := by
  refine Band.checked
    (.x (.y .leaf .leaf) (.y (.x (.x (.y (.z .leaf .leaf) (.x .leaf .leaf)) (.x .leaf .leaf)) .leaf)
    .leaf)) ?_
  decide +kernel

theorem box63 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨2199023255552,4398046511104⟩ ⟨26388279066624,52776558133248⟩ := by
  refine Band.checked
    (.y (.x (.y .leaf .leaf) (.x (.z (.x (.y (.z (.x .leaf (.z (.y (.y .leaf .leaf) .leaf) .leaf))
    .leaf) .leaf) (.y (.z .leaf .leaf) .leaf)) .leaf) .leaf)) (.x (.y .leaf .leaf) (.z (.x (.y
    .leaf (.x .leaf .leaf)) (.x .leaf .leaf)) .leaf))) ?_
  decide +kernel

theorem box64 : Band.Clear test
    ⟨4398046511104,8796093022208⟩ ⟨2199023255552,4398046511104⟩ ⟨0,52776558133248⟩ := by
  refine Band.checked
    (.y (.y .leaf (.z .leaf .leaf)) .leaf) ?_
  decide +kernel

theorem box65 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,4398046511104⟩ ⟨52776558133248,105553116266496⟩ := by
  refine Band.checked
    (.y (.x (.y (.z (.x .leaf (.z (.y (.x (.y (.z .leaf .leaf) (.z .leaf .leaf)) .leaf) (.x (.z .leaf
    .leaf) .leaf)) (.y (.x (.z (.z .leaf .leaf) (.z .leaf .leaf)) (.x (.y (.z .leaf (.x (.y (.z
    .leaf .leaf) .leaf) .leaf)) .leaf) .leaf)) .leaf))) (.y (.y (.x .leaf (.y (.z (.x .leaf (.y (.z
    (.x (.y (.z (.x .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)) .leaf) .leaf)) (.x .leaf
    .leaf)) (.x .leaf .leaf))) (.x (.z .leaf .leaf) .leaf)) (.z .leaf (.z .leaf .leaf))) (.x (.x
    (.x .leaf (.z .leaf .leaf)) .leaf) .leaf)) ?_
  decide +kernel

theorem box66 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨4398046511104,8796093022208⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.x (.z (.x (.y (.z (.x .leaf (.x (.y .leaf .leaf) .leaf)) (.x .leaf (.y (.z .leaf .leaf)
    .leaf))) (.x .leaf .leaf)) (.x (.z .leaf (.x (.y (.z .leaf .leaf) .leaf) .leaf)) .leaf)) (.x
    (.x (.z (.x .leaf .leaf) .leaf) .leaf) .leaf)) (.z .leaf .leaf)) ?_
  decide +kernel

theorem box67 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨8796093022208,17592186044416⟩ ⟨0,105553116266496⟩ := by
  refine Band.checked
    (.x (.z .leaf (.x (.z .leaf (.x (.y .leaf .leaf) .leaf)) (.z .leaf .leaf))) (.x (.y .leaf .leaf)
    .leaf)) ?_
  decide +kernel

theorem box20 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1924145348608,2199023255552⟩ ⟨19791209299968,26388279066624⟩ := by
  apply Band.joinZ
  · exact box21
  exact box22

theorem box18 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1649267441664,2199023255552⟩ ⟨19791209299968,26388279066624⟩ := by
  apply Band.joinY
  · exact box19
  exact box20

theorem box17 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1649267441664,2199023255552⟩ ⟨19791209299968,26388279066624⟩ := by
  apply Band.joinX
  · exact box18
  exact box23

theorem box15 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1649267441664,2199023255552⟩ ⟨13194139533312,26388279066624⟩ := by
  apply Band.joinZ
  · exact box16
  exact box17

theorem box13 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨13194139533312,26388279066624⟩ := by
  apply Band.joinY
  · exact box14
  exact box15

theorem box11 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨13194139533312,26388279066624⟩ := by
  apply Band.joinX
  · exact box12
  exact box13

theorem box9 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinZ
  · exact box10
  exact box11

theorem box7 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinY
  · exact box8
  exact box9

theorem box6 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,2199023255552⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinX
  · exact box7
  exact box24

theorem box34 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1649267441664,2199023255552⟩ ⟨26388279066624,39582418599936⟩ := by
  apply Band.joinX
  · exact box35
  exact box36

theorem box33 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1649267441664,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinZ
  · exact box34
  exact box37

theorem box31 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinY
  · exact box32
  exact box33

theorem box30 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinX
  · exact box31
  exact box38

theorem box28 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨1099511627776,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinX
  · exact box29
  exact box30

theorem box26 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨0,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinY
  · exact box27
  exact box28

theorem box25 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,2199023255552⟩ ⟨26388279066624,52776558133248⟩ := by
  apply Band.joinX
  · exact box26
  exact box39

theorem box5 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,2199023255552⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinZ
  · exact box6
  exact box25

theorem box48 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,2748779069440⟩ ⟨0,13194139533312⟩ := by
  apply Band.joinZ
  · exact box49
  exact box50

theorem box47 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,3298534883328⟩ ⟨0,13194139533312⟩ := by
  apply Band.joinY
  · exact box48
  exact box51

theorem box46 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨0,13194139533312⟩ := by
  apply Band.joinX
  · exact box47
  exact box52

theorem box56 : Band.Clear test
    ⟨2199023255552,3298534883328⟩ ⟨2199023255552,2748779069440⟩ ⟨13194139533312,19791209299968⟩ := by
  apply Band.joinY
  · exact box57
  exact box58

theorem box55 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,2748779069440⟩ ⟨13194139533312,19791209299968⟩ := by
  apply Band.joinX
  · exact box56
  exact box59

theorem box54 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,2748779069440⟩ ⟨13194139533312,26388279066624⟩ := by
  apply Band.joinZ
  · exact box55
  exact box60

theorem box53 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨13194139533312,26388279066624⟩ := by
  apply Band.joinY
  · exact box54
  exact box61

theorem box45 : Band.Clear test
    ⟨2199023255552,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinZ
  · exact box46
  exact box53

theorem box43 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨2199023255552,3298534883328⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinX
  · exact box44
  exact box45

theorem box42 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨2199023255552,4398046511104⟩ ⟨0,26388279066624⟩ := by
  apply Band.joinY
  · exact box43
  exact box62

theorem box41 : Band.Clear test
    ⟨0,4398046511104⟩ ⟨2199023255552,4398046511104⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinZ
  · exact box42
  exact box63

theorem box40 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨2199023255552,4398046511104⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinX
  · exact box41
  exact box64

theorem box4 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,4398046511104⟩ ⟨0,52776558133248⟩ := by
  apply Band.joinY
  · exact box5
  exact box40

theorem box3 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,4398046511104⟩ ⟨0,105553116266496⟩ := by
  apply Band.joinZ
  · exact box4
  exact box65

theorem box2 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,8796093022208⟩ ⟨0,105553116266496⟩ := by
  apply Band.joinY
  · exact box3
  exact box66

theorem box1 : Band.Clear test
    ⟨0,8796093022208⟩ ⟨0,17592186044416⟩ ⟨0,105553116266496⟩ := by
  apply Band.joinY
  · exact box2
  exact box67

end Narrow.Moving

end Resolution
end ContactSeries
end Impact

end Tidal.LongRange

end ThreeBody.Space
