module

public import ThreeBody.SpaceFlyoutCoulombImpactRowPhysical
public import ThreeBody.SpaceFlyoutCoulombImpactRowResponse

/-! # Scalar inputs for the finite observation map -/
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
/-- Scalar contact data. The argument names agree with Readout.
The two velocities are divided by the radius of the third body. -/
structure Data where
  I : ℝ
  Λ : ℝ
  z : ℝ
  p : ℝ
  y : ℝ
  V : ℝ
  a : ℝ
  g : ℝ
  h : ℝ
  w : ℝ
  r : ℝ

def data (I Λ : ℝ) (m : Constants) (o : Initial) : Data :=
  ⟨I,Λ,o.z,o.g₃/3,o.f₃/3,o.j₆/9,o.a₂,m.g,m.pressure,m.shift,m.mix⟩

def snapshot (M : Masses) (ℓ H : ℝ) (x y d : E) : Data :=
  ⟨outerMass M*‖x‖^2,innerMass M*ℓ^2,⟪x,d⟫/‖x‖,⟪x,y⟫/‖x‖^2,⟪y,d⟫/‖x‖,
    ‖y‖^2/‖x‖^2,9*H/(5*ℓ^2),M.G*M.total/‖x‖^3,M.G*M.m₁/‖x‖^3,
    (left M-right M)*(ℓ/‖x‖),left M*right M*(ℓ/‖x‖)^2⟩

lemma snapshot_eq (M : Masses) (H : ℝ) (x y d : E) (hl : 0<ℓ) (hx : 0<‖x‖) :
    snapshot M ℓ H x y d=
      data (outerMass M*‖x‖^2) (innerMass M*ℓ^2) (constants M ℓ ‖x‖)
        (initial ℓ ‖x‖ H x y d) := by
  unfold data snapshot
  rw [pressure_eq M hl hx]
  simp only [initial,constants,Constants.shift,Constants.mix]
  congr 1 <;> ring

namespace Data

def c0 (b : Data) := b.I
def c1 (_b : Data) : ℝ := 0
def c2 (_b : Data) : ℝ := 0
def c3 (b : Data) := 2*b.I*b.p
def c4 (b : Data) := b.Λ
def c5 (_b : Data) : ℝ := 0
def c6 (b : Data) := b.I*(b.V-b.g)+b.Λ*b.a
def c7 (_b : Data) : ℝ := 0
def c8 (b : Data) := b.Λ*b.a^2/28
def c9 (b : Data) := -b.I*b.g*b.p/3
def c10 (b : Data) := b.Λ*(-b.a^3/63+4*second b.h b.z/35)
def c11 (_b : Data) : ℝ := 0
def c12 (b : Data) :=
  b.I*b.g/12*(b.g-b.V+3*b.p^2)+
    b.Λ*(215*b.a^4/25872+b.a*second b.h b.z/11+5*third b.h b.w b.z/66)
def c13 (b : Data) := -18*b.Λ*b.h*(5*b.p*b.z^2-b.p-2*b.z*b.y)/91
def c14 (b : Data) :=
  b.Λ*(-1213*b.a^5/252252-2*b.a^2*second b.h b.z/637+
    90*b.a*third b.h b.w b.z/1001+27*fourth b.h b.w b.r b.z/2002)
def c17 (b : Data) := response b.Λ b.z b.p b.y b.a b.h b.w b.r

end Data

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
