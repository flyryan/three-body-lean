module

public import ThreeBody.SpaceFlyoutCoulombImpactProgSim

/-! # One forward step of the Gram series at arbitrary order -/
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
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat

variable {S T₀ : Type} [Engine S] [Engine T₀]

/-- The four successive blocks in the triangular update. -/
structure Source (S : Type) where
  tilt : S
  recoil : S
  outer : S
  h : S
  i : S
  j : S
  low : S

structure SourceEq (R : S → T₀ → Prop) (u : Source S) (v : Source T₀) : Prop where
  tilt : R u.tilt v.tilt
  recoil : R u.recoil v.recoil
  outer : R u.outer v.outer
  h : R u.h v.h
  i : R u.i v.i
  j : R u.j v.j
  low : R u.low v.low

structure Primary (S : Type) where
  a : S
  d : S
  p : S
  core : S

structure PrimaryEq (R : S → T₀ → Prop) (u : Primary S) (v : Primary T₀) : Prop where
  a : R u.a v.a
  d : R u.d v.d
  p : R u.p v.p
  core : R u.core v.core

structure Cross (S : Type) where
  e : S
  f : S
  g : S
  b : S
  c : S

structure CrossEq (R : S → T₀ → Prop) (u : Cross S) (v : Cross T₀) : Prop where
  e : R u.e v.e
  f : R u.f v.f
  g : R u.g v.g
  b : R u.b v.b
  c : R u.c v.c

structure Final (S : Type) where
  sqMean : S
  sqDiff : S
  mean : S
  drift : S

structure FinalEq (R : S → T₀ → Prop) (u : Final S) (v : Final T₀) : Prop where
  sqMean : R u.sqMean v.sqMean
  sqDiff : R u.sqDiff v.sqDiff
  mean : R u.mean v.mean
  drift : R u.drift v.drift

def seed (u : Input S) : Layer S :=
  ⟨num 1,u.z,num 1,num 0,num 0,num 0,num 0,num 0,num 0,num 0,
    num 1,num 0,num 0,num 0,num 0,num 1,num 0,num 1,num 0⟩

/-- First the shifted forces and products of velocities, then the
nonsingular part of the coefficient in the radial equation. -/
def source (u : Input S) (l : Table S) (n : ℕ) : Source S :=
  let cv := middle l n
  let neg := (num 0 -ₚ num 9 : S)
  let h₀ := (num 2 *ₚ cv Layer.core Layer.d +ₚ num 2 *ₚ cv Layer.tilt Layer.e) /ₚ (n+2)
  let i₀ := if n=2 then num 0 else quotient
    (cv Layer.core Layer.f +ₚ cv Layer.tilt Layer.g +ₚ
      cv Layer.recoil Layer.d +ₚ cv Layer.outer Layer.e) n 2
  let j₀ := if n=6 then num 9 *ₚ u.V else quotient
    (num 2 *ₚ cv Layer.recoil Layer.f +ₚ num 2 *ₚ cv Layer.outer Layer.g) n 6
  ⟨neg *ₚ u.h *ₚ lag l n 4 Layer.drift,
   neg *ₚ u.g *ₚ u.r *ₚ lag l n 8 Layer.drift,
   neg *ₚ u.g *ₚ lag l n 6 Layer.mean, h₀, i₀, j₀,
   adjust l n Layer.a Layer.p /ₚ n +ₚ
      neg *ₚ u.h *ₚ (lag l n 6 Layer.mean -ₚ u.w *ₚ lag l n 6 Layer.drift)⟩

/-- Solve the single central equation using the prescribed energy at n=2. -/
def primary (u : Input S) (l : Table S) (n : ℕ) (k : Source S) : Primary S :=
  let a₀ := if n=2 then u.a else quotient
    (num 2 *ₚ (k.h +ₚ k.low +ₚ middle l n Layer.core Layer.a +ₚ
      k.tilt *ₚ u.z +ₚ middle l n Layer.tilt Layer.b)) (n*(n+1)) 6
  ⟨a₀,num n *ₚ a₀ /ₚ 2,
    (num 0 -ₚ num 3 /ₚ 2) *ₚ a₀ -ₚ adjust l n Layer.a Layer.p /ₚ (2*n),
    num 3 *ₚ a₀ +ₚ k.low⟩

/-- The two velocity projections at n=3 contain the only free odd data. -/
def mixed (u : Input S) (l : Table S) (n : ℕ) (k : Source S) (j₀ : Primary S) : Cross S :=
  let cv := middle l n
  let e₀ := (k.i +ₚ j₀.core *ₚ u.z +ₚ cv Layer.core Layer.b +ₚ
      k.tilt +ₚ cv Layer.tilt Layer.c) /ₚ (n+1)
  let f₀ := if n=3 then num 3 *ₚ u.y else quotient
    (k.i +ₚ k.recoil +ₚ cv Layer.recoil Layer.a +ₚ k.outer *ₚ u.z +ₚ
     cv Layer.outer Layer.b) n 3
  let g₀ := if n=3 then num 3 *ₚ u.p else quotient
    (k.j +ₚ k.recoil *ₚ u.z +ₚ cv Layer.recoil Layer.b +ₚ k.outer +ₚ
     cv Layer.outer Layer.c) n 3
  ⟨e₀,f₀,g₀,(e₀ +ₚ f₀) /ₚ n,num 2 *ₚ g₀ /ₚ n⟩

def completeSides (u : Input S) (l : Table S) (n : ℕ) (q₀ : Cross S) : Final S :=
  let x₀ := q₀.c +ₚ u.r *ₚ lag l n 4 Layer.a
  let y₀ := num 2 *ₚ lag l n 2 Layer.b -ₚ u.w *ₚ lag l n 4 Layer.a
  let mix := adjust l n Layer.sqDiff Layer.drift
  let slope := (num 0 -ₚ num 3 /ₚ 2 : S)
  ⟨x₀,y₀,
    slope *ₚ x₀ -ₚ (adjust l n Layer.sqMean Layer.mean +ₚ u.r *ₚ mix) /ₚ (2*n),
    slope *ₚ y₀ -ₚ (adjust l n Layer.sqMean Layer.drift +ₚ
      adjust l n Layer.sqDiff Layer.mean -ₚ u.w *ₚ mix) /ₚ (2*n)⟩

def assemble (i₀ : Source S) (j₀ : Primary S) (k₀ : Cross S) (r₀ : Final S) : Layer S :=
  ⟨j₀.a,k₀.b,k₀.c,j₀.d,k₀.e,k₀.f,k₀.g,i₀.h,i₀.i,i₀.j,j₀.p,j₀.core,
    i₀.tilt,i₀.recoil,i₀.outer,r₀.sqMean,r₀.sqDiff,r₀.mean,r₀.drift⟩

def step (u : Input S) (l : Table S) (n : ℕ) : Layer S :=
  let i₀ := source u l n
  let j₀ := primary u l n i₀
  let k₀ := mixed u l n i₀ j₀
  assemble i₀ j₀ k₀ (completeSides u l n k₀)

theorem seed_sim {R : S → T₀ → Prop} {u₀ : Input S} {v₀ : Input T₀}
    (sim : Sim R) (info : Reads R u₀ v₀) : Agrees R (seed u₀) (seed v₀) := by
  constructor
  all_goals first | exact info.z | exact sim.nat _

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
