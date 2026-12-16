module

public import ThreeBody.SpaceFlyoutCoulombImpactProgParity

/-! # Odd coefficients vanish when both velocity projections vanish -/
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
variable {u₀ : Input ℝ} (hp : u₀.p=0) (hy : u₀.y=0)
include hp hy

lemma step_zero {l : Table ℝ} (q₀ : Flat l n) (ho : n%2=1) : step u₀ l n=empty := by
  have h₂ : n≠2 := by omega
  have h₆ : n≠6 := by omega
  simp [step,source,primary,mixed,completeSides,assemble,
    q₀.convolution_zero ho Layer.core Layer.d rfl rfl,
    q₀.convolution_zero ho Layer.tilt Layer.e rfl rfl,
    q₀.convolution_zero ho Layer.core Layer.f rfl rfl,
    q₀.convolution_zero ho Layer.tilt Layer.g rfl rfl,
    q₀.convolution_zero ho Layer.recoil Layer.d rfl rfl,
    q₀.convolution_zero ho Layer.outer Layer.e rfl rfl,
    q₀.convolution_zero ho Layer.recoil Layer.f rfl rfl,
    q₀.convolution_zero ho Layer.outer Layer.g rfl rfl,
    q₀.adjust_zero ho Layer.a Layer.p rfl rfl,
    q₀.convolution_zero ho Layer.core Layer.a rfl rfl,
    q₀.convolution_zero ho Layer.tilt Layer.b rfl rfl,
    q₀.convolution_zero ho Layer.core Layer.b rfl rfl,
    q₀.convolution_zero ho Layer.tilt Layer.c rfl rfl,
    q₀.convolution_zero ho Layer.recoil Layer.a rfl rfl,
    q₀.convolution_zero ho Layer.outer Layer.b rfl rfl,
    q₀.convolution_zero ho Layer.recoil Layer.b rfl rfl,
    q₀.convolution_zero ho Layer.outer Layer.c rfl rfl,
    q₀.adjust_zero ho Layer.sqDiff Layer.drift rfl rfl,
    q₀.adjust_zero ho Layer.sqMean Layer.mean rfl rfl,
    q₀.adjust_zero ho Layer.sqMean Layer.drift rfl rfl,
    q₀.adjust_zero ho Layer.sqDiff Layer.mean rfl rfl,
    q₀.delayed ho Layer.drift rfl (by decide : 0<4) (by decide),
    q₀.delayed ho Layer.drift rfl (by decide : 0<8) (by decide),
    q₀.delayed ho Layer.mean rfl (by decide : 0<6) (by decide),
    q₀.delayed ho Layer.drift rfl (by decide : 0<6) (by decide),
    q₀.delayed ho Layer.a rfl (by decide : 0<4) (by decide),
    q₀.delayed ho Layer.b rfl (by decide : 0<2) (by decide),quotient_real,
    h₂,h₆,Engine.num,Engine.add,Engine.mul,Engine.sub,Engine.byNat,hp,hy,empty]

lemma zero_layers (n : ℕ) : Flat (book u₀ n) (n+1) := by
  induction n with
  | zero => intro i hi ho; omega
  | succ n ih =>
    intro i hi ho
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · rw [present]
      exact step_zero hp hy ih ho
    rw [past _ (Nat.lt_succ_iff.mp h)]
    exact ih i h ho

theorem stationary {j : ℕ} (hj : j≤n) (ho : j%2=1) : batch u₀ n j=0 := by
  have h := zero_layers hp hy n
  have h' : Flat (book u₀ n) j := fun k hk => h k (by omega)
  simp [batch,h j (by omega) ho,h'.delayed ho Layer.a rfl
    (by decide : 0<4) (by decide),Engine.add,Engine.mul,empty]

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
