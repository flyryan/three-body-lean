module

public import ThreeBody.SpaceFlyoutCoulombImpactEulerShift

/-! # Newton force factors at three normalized unit distances -/
@[expose] public section
noncomputable section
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
structure Constants where
  b : ℝ
  c : ℝ
  k : ℝ
  h : ℝ
  g : ℝ

/-- Inner mass fractions, radius quotient, and two force scales. -/
def constants (M : Masses) (ℓ R : ℝ) : Constants where
  b := left M
  c := right M
  k := ℓ/R
  h := M.G*M.m₁/(ℓ*R^2)
  g := (M.G*M.total)/R^3

def nearB (p : Constants) (X Y : ℝ → E) (u : ℝ) :=
  Y u+(p.c*p.k*u^2) • X u

def nearC (p : Constants) (X Y : ℝ → E) (u : ℝ) :=
  Y u+(-p.b*p.k*u^2) • X u

def inverseCube (X : ℝ → E) (u : ℝ) : ℝ := (‖X u‖^3)⁻¹

lemma gravity_scale (ha : 0<a) (x : E) :
    pull (a • x) = (a^2)⁻¹ • pull x := by
  rw [pull,pull,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,mul_inv,
    smul_smul,smul_smul]
  congr 1
  field_simp

lemma gravity_neg (x : E) : pull (-x)= -pull x := by
  rw [pull,pull,norm_neg,smul_neg]

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma side_forces (u : ℝ) :
    pull ((f (τ+u^3)).2.1-(f (τ+u^3)).1)=
      -((R^2)⁻¹ • pull (nearB (constants M ℓ R) X Y u)) ∧
    pull ((f (τ+u^3)).2.2-(f (τ+u^3)).1)=
      -((R^2)⁻¹ • pull (nearC (constants M ℓ R) X Y u)) := by
  have hy : Flyout.offset M (f (τ+u^3))=R • Y u := l.outer u
  have hm (k : ℝ) : R • Y u+k • (ℓ*u^2) • X u =
      R • (Y u+(k*(ℓ/R)*u^2) • X u) := by
    have hr := l.distant
    rw [smul_add,smul_smul,smul_smul,show R*(k*(ℓ/R)*u^2)=k*(ℓ*u^2) by field_simp]
  constructor
  · rw [←neg_sub,gravity_neg,Flyout.first M,hy,l.inner,hm,gravity_scale l.distant]
    rfl
  rw [←neg_sub,gravity_neg,Flyout.second M,hy,l.inner,hm,gravity_scale l.distant]
  rfl

lemma side_units : ‖nearB (constants M ℓ R) X Y 0‖=1 ∧
    ‖nearC (constants M ℓ R) X Y 0‖=1 := by
  simp [nearB,nearC,l.outer_unit]

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
