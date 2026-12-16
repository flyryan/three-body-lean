module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterNode

/-! # From inertial data to physical contact records -/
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

open Lift
open Shooting.Inclined (total)

/-- A physical orbit with a first positive contact between bodies
two and three, defined for all real times. -/
structure Event (t : ℝ) where
  m : Masses
  q : Triple3
  v : Triple3
  f : ℝ → Triple3
  hit : Realization m q v f t

namespace Event

variable {t : ℝ}

noncomputable def size (u : Event t) : ℝ → ℝ := inertiaAt u.m u.f
noncomputable def energy (u : Event t) := u.m.energyOf u.q u.v
noncomputable def angular (u : Event t) := total u.m u.q u.v
noncomputable def row (u : Event t) (n : ℕ) := term (chart u.size t) n

end Event

/-- Internal data describing the measured coefficients of an event. -/
structure Describes (i : Data) (u : Event t) : Prop where
  energy : u.energy = Lift.energy i
  angular : u.angular = Lift.angular i
  norm_sq : ‖u.angular‖^2 = Lift.spin i
  low : ∀ n, n<10 → u.row n = i.coefficient n
  odd : ∀ n, n%2=1 → u.row n = 0
  even : ∀ m n, n≤m → halfBatch (input i) m n = u.row n

structure Ready (i : Data) : Prop where
  valid : Possible i
  size : i.I=1
  stopped : i.p=0
  axial : i.y=0
  positive : 0 < i.V

variable {i j : Data} {u v : Event t}

theorem Ready.produce (r₀ : Ready i) {G₀ : ℝ} (hG : 0<G₀) :
    ∃ M R ℓ, M.G=G₀ ∧ ScaleFor i M R ℓ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u : Event t, u.m=M ∧ Describes i u := by
  obtain ⟨M,R,ℓ,he,hq,h⟩ := r₀.valid.provide hG
  refine ⟨M,R,ℓ,he,hq,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨Q,V,D,f,k⟩ := ht
  have hd := k.global (by simpa [r₀.stopped] using r₀.positive)
  subst D
  exact ⟨⟨M,Q,V,f,realization k r₀.size r₀.stopped⟩,rfl,k.run.total,k.vector,
    (congrArg (fun w => ‖w‖^2) k.vector).trans k.allowed.angular_sq,fun _ hn => k.coefficient (by omega),
    fun _ ho => stationary_term r₀.stopped r₀.axial k ho,
    fun _ _ hn => read_half _ rfl r₀.stopped r₀.axial k hn⟩

theorem Describes.matches {m : ℕ} (a : Describes i u) (b : Describes j v)
    (lo : ∀ n, n<10 → i.coefficient n = j.coefficient n)
    (hi : ∀ n, 10≤n → n≤m → n%2=0 → gap m n (input i) (input j)=0)
    (hm : m%2=0) : Jet (m+1) u.size t v.size t := by
  rw [term_jet]
  intro n hn
  change u.row n=v.row n
  by_cases h : n<10
  · rw [a.low n h,b.low n h,lo n h]
  by_cases ho : n%2=1
  · rw [a.odd n ho,b.odd n ho]
  have he := hi n (by omega) (by omega) (by omega)
  change halfBatch _ m n-halfBatch _ m n=0 at he
  rw [a.even _ _ (by omega),b.even _ _ (by omega)] at he
  exact sub_eq_zero.mp he

theorem Describes.delta (a : Describes i u) (b : Describes j v) (m : ℕ) :
    gap m m (input i) (input j)=u.row m-v.row m := by
  change halfBatch _ m m-halfBatch _ m m=_
  rw [a.even m m le_rfl,b.even m m le_rfl]

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
