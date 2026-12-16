module

public import ThreeBody.SpaceFlyoutCoulombImpactKnownOrders

/-! # Normalizing the contact distance and the sign of the slope -/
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
namespace Resolution

/-- A signed change of time scale at contact. The sign simultaneously
reverses both velocity projections. The masses and gravity stay fixed. -/
def rescale (i : Data) (b : ℝ) : Data :=
  ⟨i.I/b^4,i.Λ,i.z,b^3*i.p,b^3*i.y,b^6*i.V,b^2*i.a,
    b^6*i.g,b^6*i.h,b^2*i.w,b^4*i.r⟩

lemma rescale_allowed {i : Data} (h : Lift.Possible i) (hb : b≠0) :
    Lift.Possible (rescale i b) := by
  have hx : 0 < b^6 := by positivity
  refine ⟨div_pos h.size (by positivity),h.cusp,mul_pos hx h.single,
    mul_lt_mul_of_pos_left h.apart hx,?_,?_,h.cosine,?_,?_⟩
  · simp only [rescale]
    field_simp
    linear_combination h.balance
  · simp only [rescale]
    linear_combination b^12*h.gravity
  · simp only [rescale]
    convert mul_le_mul_of_nonneg_left h.speed hx.le using 1
    ring
  simp only [rescale]
  convert mul_le_mul_of_nonneg_left h.gram hx.le using 1 <;> ring

lemma rescale_units {i : Data} {R : ℝ} (j : Lift.ScaleFor i M R ℓ)
    (hb : b≠0) : Lift.ScaleFor (rescale i b) M (R/b^2) ℓ := by
  refine ⟨div_pos j.far (by positivity),j.close,?_,j.cusp,?_,?_,j.cube,?_,?_⟩
  · simp only [rescale,←j.weight]; ring
  · simp only [rescale,←j.full,div_pow,div_div_eq_mul_div]; ring
  · simp only [rescale,←j.single,div_pow,div_div_eq_mul_div]; ring
  · simp only [rescale,←j.shift,div_div_eq_mul_div]; ring
  simp only [rescale,←j.mix,div_pow,div_div_eq_mul_div]; ring

namespace Frame

def warp (d₀ : Frame) (b : ℝ) : Frame :=
  { d₀ with A:=b^2*d₀.A,size:=d₀.size/b^4,p:=b^3*d₀.p,q:=b^3*d₀.q }

variable {d₀ : Frame}

lemma warp_read (d₀ : Frame) (s : ℝ) (hb : b≠0) :
    (d₀.warp b).atSign s=rescale (d₀.atSign s) b := by
  simp only [warp,rescale,atSign,tau,cusp,mixing,singleMass,skew,whole]
  congr 1 <;> first | ring1 | field_simp

lemma Valid.warped (j : d₀.Valid) (hb : b≠0) : (d₀.warp b).Valid :=
  ⟨div_pos j.size (by positivity),mul_pos (by positivity) j.plus,j.mix,j.body,j.total,
    j.motion,j.angle,j.bound,j.gravity⟩

lemma Fits.warped (j : d₀.Fits M) (hb : b≠0) : (d₀.warp b).Fits M := by
  obtain ⟨R,ℓ,h⟩ := j.scale
  refine ⟨j.valid.warped hb,?_,?_,R/b^2,ℓ,?_⟩
  · rw [warp_read _ _ hb]; exact rescale_allowed j.first hb
  · rw [warp_read _ _ hb]; exact rescale_allowed j.other hb
  rw [warp_read _ _ hb]
  exact rescale_units h hb

end Frame

end Resolution

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
