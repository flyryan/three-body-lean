module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesPull

/-! # Four scalar factors in the normalized equations -/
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
def core (p : Constants) (P Q S : ℝ → ℝ) (u : ℝ) :=
  (2-2*P u) + u^6*((-9*p.h*p.k)*(p.b*S u+p.c*Q u))

def deflect (p : Constants) (Q S : ℝ → ℝ) (u : ℝ) :=
  u^4*((9*p.h)*(S u-Q u))

def reaction (p : Constants) (Q S : ℝ → ℝ) (u : ℝ) :=
  u^8*((9*p.g*p.b*p.c*p.k)*(S u-Q u))

def drift (p : Constants) (Q S : ℝ → ℝ) (u : ℝ) :=
  u^6*((-9*p.g)*(p.b*Q u+p.c*S u))

structure Dynamics (p : Constants) (X Y : ℝ → E) (P Q S : ℝ → ℝ) : Prop where
  close : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler (euler X) u =
    -euler X u+core p P Q S u • X u+deflect p Q S u • Y u
  far : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler (euler Y) u =
    (3:ℝ) • euler Y u+reaction p Q S u • X u+drift p Q S u • Y u

lemma close_algebra {R : ℝ} (hR : 0<R) (hℓ : 0<ℓ) (hu : u≠0)
    (hκ : ℓ^3=9*gm M/2) (P Q S : ℝ → ℝ) (hi : (ℓ*u^2) • (x+y-(2:ℝ) • d) =
      (9*u^6) • (-(gm M • ((ℓ*u^2)^2)⁻¹ • P u • d)+
        (M.G*M.m₁) • (-((R^2)⁻¹ • Q u • (w+(right M*(ℓ/R)*u^2) • d))-
          -((R^2)⁻¹ • S u • (w+(-left M*(ℓ/R)*u^2) • d))))) :
    x = -y + core (constants M ℓ R) P Q S u • d +
      deflect (constants M ℓ R) Q S u • w := by
  apply smul_right_injective E (mul_ne_zero hℓ.ne' (pow_ne_zero 2 hu))
  dsimp only
  rw [show x=(x+y-(2:ℝ) • d)-y+(2:ℝ) • d by abel,smul_add,smul_sub,hi]
  simp only [core,deflect,constants,show gm M=2*ℓ^3/9 by linarith only [hκ]]
  match_scalars <;> field_simp <;> ring

lemma far_algebra {R : ℝ} (hR : 0<R) (u ℓ : ℝ) (Q S : ℝ → ℝ) (hi : R • (x-(3:ℝ) • y) =
      (9*u^6) • (M.G*M.total) •
        (left M • -((R^2)⁻¹ • Q u • (w+(right M*(ℓ/R)*u^2) • d))+
         right M • -((R^2)⁻¹ • S u • (w+(-left M*(ℓ/R)*u^2) • d)))) :
    x = (3:ℝ) • y + reaction (constants M ℓ R) Q S u • d +
      drift (constants M ℓ R) Q S u • w := by
  apply smul_right_injective E hR.ne'
  dsimp only
  rw [show x=x-(3:ℝ) • y+(3:ℝ) • y by abel,smul_add,hi]
  simp only [reaction,drift,constants]
  match_scalars <;> field_simp <;> ring

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma dynamics :
    Dynamics (constants M ℓ R) X Y (inverseCube X)
      (inverseCube (nearB (constants M ℓ R) X Y))
      (inverseCube (nearC (constants M ℓ R) X Y)) := by
  constructor
  · filter_upwards [l.close_equation,self_mem_nhdsWithin] with u hu hn
    have hu' : u≠0 := hn
    have hl := l.positive
    obtain ⟨hb,hc⟩ := l.side_forces u
    rw [Ejection.relative_accel,Ejection.disturbance,Detection.attraction,hb,hc,l.inner u,
      gravity_scale (mul_pos hl (sq_pos_of_ne_zero hu'))] at hu
    exact close_algebra (u:=u) (d:=X u) (w:=Y u) l.distant hl hu' l.leading
      (inverseCube X) (inverseCube (nearB (constants M ℓ R) X Y))
      (inverseCube (nearC (constants M ℓ R) X Y)) hu
  filter_upwards [l.far_equation] with u hu
  obtain ⟨hb,hc⟩ := l.side_forces u
  have hh := hu.2
  rw [force,Flyout.offset_accel,hb,hc] at hh
  exact far_algebra (M:=M) (d:=X u) (w:=Y u) l.distant u ℓ
    (inverseCube (nearB (constants M ℓ R) X Y))
    (inverseCube (nearC (constants M ℓ R) X Y)) hh

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
