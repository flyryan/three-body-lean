module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesSteps

/-! # Positive integral orders and the sole free internal coefficient -/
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
/-- Part of the central scalar force determined by levels below n. -/
def Rows.low (v : Rows) (m : Constants) (n : ℕ) :=
  correction v.a v.p n/n+offset 6 (fun i =>
    (-9*m.h*m.k)*(m.b*v.s i+m.c*v.q i)) n

lemma indicial_ne (hn : n≠2) : (n:ℝ)*(n+1)-6 ≠ 0 := by
  rw [show (n:ℝ)*(n+1)-6=((n:ℝ)-2)*(n+3) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn)) (by positivity)

namespace Orbit
variable {m : Constants} {o : Initial} {v₀ : Rows} (j₀ : Orbit m o v₀)
include j₀

lemma diagonal (hn : 0<n) :
    v₀.coreF m n=3*v₀.a n+v₀.low m n := by
  rw [Rows.coreF,Rows.low,j₀.first_cube hn,constant,ite_eq_right hn.ne']
  ring

/-- The only pole of the inner recurrence at positive integral degree
is level 2, where the specific binding energy fixes the coefficient. -/
lemma a_step (hn : 0<n) (hn' : n≠2) : v₀.a n =
    2*(v₀.h n+v₀.low m n+mid (v₀.coreF m) v₀.a n+
        v₀.tiltF m n*o.z+mid (v₀.tiltF m) v₀.b n)/(n*(n+1)-6:ℝ) := by
  have h₁ := j₀.dc n
  rw [ends _ _ hn,ends _ _ hn,j₀.zero_k,tilt_zero,j₀.a₀,j₀.b₀,
    j₀.diagonal hn,j₀.d_step] at h₁
  apply (eq_div_iff (indicial_ne hn')).mpr
  linarith only [h₁]

end Orbit

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem coefficients : Orbit (constants M ℓ R)
    (initial ℓ R (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d)
    (rows (constants M ℓ R) X Y) := ⟨l.equations,l.seeded⟩

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
