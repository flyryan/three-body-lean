module

public import ThreeBody.SpaceFlyoutCoulombImpactProgStationary

/-! # Omitting the vanishing layers at stationary contact -/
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

def blank {S : Type} [Engine S] : Layer S :=
  ⟨num 0,num 0,num 0,num 0,num 0,num 0,num 0,num 0,num 0,num 0,
   num 0,num 0,num 0,num 0,num 0,num 0,num 0,num 0,num 0⟩

def halfFill (u : Input S) : ℕ → Array (Layer S)
  | 0 => #[seed u]
  | n+1 =>
    let v := halfFill u n
    v.push (if (n+1)%2=1 then blank else step u (fetch u v) (n+1))

def halfBook (u : Input S) (n : ℕ) := fetch u (halfFill u n)

def halfBatch (u : Input S) (n : ℕ) : ℕ → S :=
  let xs := halfBook u n
  fun j => u.I *ₚ (xs j).c +ₚ u.Λ *ₚ lag xs j 4 Layer.a

lemma halfSize (u : Input S) (n : ℕ) : (halfFill u n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [halfFill,Array.size_push,ih]

lemma halfStart (u : Input S) : halfBook u 0 0=seed u := by rfl

lemma halfPast (u : Input S) {i : ℕ} (hi : i≤n) :
    halfBook u (n+1) i=halfBook u n i := by
  unfold halfBook
  rw [halfFill]
  simp only [fetch,Array.getElem?_push,halfSize,ite_eq_right (show i≠n+1 by omega)]

lemma halfPresent (u : Input S) (n : ℕ) :
    halfBook u (n+1) (n+1)=if (n+1)%2=1 then blank else step u (halfBook u n) (n+1) := by
  unfold halfBook
  rw [halfFill]
  simp only [fetch,Array.getElem?_push,halfSize,ite_true,Option.getD_some]

namespace Sim
variable {R : S → T₀ → Prop} (sim : Sim R)
  {u₀ : Input S} {v₀ : Input T₀} (info : Reads R u₀ v₀)
include sim info

theorem halfPrefix (n : ℕ) :
    Prefix R (halfBook u₀ n) (halfBook v₀ n) (n+1) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i=0 := by omega
    rw [halfStart,halfStart]
    exact seed_sim sim info
  | succ n ih =>
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hs
    · rw [halfPresent,halfPresent]
      split
      · exact ⟨sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,
          sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0,sim.nat 0⟩
      exact sim.agree_step info ih
    rw [halfPast _ (Nat.lt_succ_iff.mp hs),halfPast _ (Nat.lt_succ_iff.mp hs)]
    exact ih _ hs

theorem halfAgree {k : ℕ} (hk : k≤n) :
    R (halfBatch u₀ n k) (halfBatch v₀ n k) := by
  have hp := sim.halfPrefix info n
  apply sim.plus (sim.times info.I (hp k (by omega)).c)
  apply sim.times info.Λ
  apply sim.back (fun i hi => hp i (by omega)) (by decide)
  exact fun h => h.a

end Sim

/-- When these two scalar velocities vanish, inserting an exact zero
layer at odd indices agrees with running all steps of the recurrence. -/
theorem skip_odd {i : Input ℝ} (hp : i.p=0) (hy : i.y=0) (n : ℕ) :
    halfFill i n=fill i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [halfFill,fill,ih]
    split
    · rename_i ho
      have hc := step_zero hp hy (zero_layers hp hy n) ho
      unfold book at hc
      rw [hc]
      simp [blank,empty,num]
    rfl

theorem half_exact {i : Input ℝ} (hp : i.p=0) (hy : i.y=0) (n k : ℕ) :
    halfBatch i n k=batch i n k := by
  simp only [halfBatch,halfBook,skip_odd hp hy]
  rfl

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
