module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeDomain

/-! # Balance and observation tests for several stopped contacts -/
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

/-- The inertia is normalized to one. Both rates which change sign
under time reversal vanish. All branches share the cusp coefficient. -/
def node {S : Type} [Engine S] (h r w z v a g cusp : S) : Input S :=
  ⟨num 1,cusp,z,num 0,num 0,v,a,g,h,w,r⟩

def datum (h r w z v a g cusp : ℝ) : Data := ⟨1,cusp,z,0,0,v,a,g,h,w,r⟩

theorem to_input (h r w z v a g cusp : ℝ) :
    node h r w z v a g cusp=input (datum h r w z v a g cusp) := by
  norm_num [node,datum,input,num]

section
variable {S : Type} [Engine S]

def balance (u : Input S) := u.g *ₚ u.r -ₚ u.Λ *ₚ u.h
def square (u : Input S) := u.w *ₚ u.w +ₚ num 4 *ₚ u.r
def shape (u : Input S) :=
  let d := u.g -ₚ u.h
  let q := square u
  num 4 *ₚ q *ₚ q *ₚ q -ₚ num 81 *ₚ d *ₚ d

def gap (m k : ℕ) (u v : Input S) :=
  halfBatch u m k -ₚ halfBatch v m k

variable {T₀ : Type} [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {u v : Input S} {u' v' : Input T₀} (hu : Reads R u u') (hv : Reads R v v')

include sim hu

theorem balance_read : R (balance u) (balance u') :=
  sim.minus (sim.times hu.g hu.r) (sim.times hu.Λ hu.h)

theorem square_read : R (square u) (square u') :=
  sim.plus (sim.times hu.w hu.w) (sim.times (sim.nat 4) hu.r)

theorem shape_read : R (shape u) (shape u') := by
  have b₀ := square_read sim hu
  have d₀ := sim.minus hu.g hu.h
  exact sim.minus (sim.times (sim.times (sim.times (sim.nat 4) b₀) b₀) b₀)
    (sim.times (sim.times (sim.nat 81) d₀) d₀)

include hv in
theorem gap_read {m k : ℕ} (hk : k ≤ m) : R (gap m k u v) (gap m k u' v') :=
  sim.minus (sim.halfAgree hu hk) (sim.halfAgree hv hk)

end

theorem possible {i : Data} (hi : i.I=1) (hp : i.p=0) (hy : i.y=0)
    (hh : 0 < i.h) (hg : i.h < i.g) (hc : 0 < i.Λ) (hv : 0 < i.V)
    (hz : i.z^2 ≤ 1) (hb : balance (input i)=0) (hs : shape (input i)=0) :
    Lift.Possible i := by
  norm_num [balance,shape,square,input,num,Engine.add,Engine.sub,Engine.mul] at hb hs
  refine ⟨by rw [hi]; norm_num,hc,hh,hg,?_,?_,hz,?_,?_⟩
  · rw [hi,one_mul]
    linarith only [hb]
  · linarith only [hs]
  · simpa [hp] using hv.le
  simpa [hp,hy] using mul_nonneg (sub_nonneg.mpr hz) hv.le

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
