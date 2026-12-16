module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesFactors

/-! # Matching convergent scalar series term by term -/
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
abbrev Coeff := ℕ → ℝ

def constant (a : ℝ) (n : ℕ) : ℝ := if n=0 then a else 0
def weight (c : Coeff) (n : ℕ) := n*c n

/-- A convergent analytic germ with an explicit coefficient function. -/
structure Expands (p : ℝ → ℝ) (a : Coeff) : Prop where
  reg : AnalyticAt ℝ p 0
  coeff : term p=a

lemma expand (hp : AnalyticAt ℝ p 0) : Expands p (term p) := ⟨hp,rfl⟩

lemma expand_const (a : ℝ) : Expands (fun _ => a) (constant a) :=
  ⟨analyticAt_const,funext (term_const a)⟩

lemma expand_dot (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) :
    Expands (fun z => ⟪X z,Y z⟫) (term (fun z => ⟪X z,Y z⟫)) :=
  expand (hx.contDiffAt.inner ℝ hy.contDiffAt).analyticAt

namespace Expands
variable {A B : Coeff} (j : Expands p A)
include j

lemma at_zero : A 0=p 0 := by rw [←j.coeff,term_zero]

lemma congr (k : Expands q B) (he : p =ᶠ[𝓝[≠] 0] q) : A=B := by
  rw [←j.coeff,←k.coeff]
  exact funext (term_eq_punctured j.reg k.reg he)

lemma add (k : Expands q B) : Expands (fun z => p z+q z) (fun n => A n+B n) := by
  rw [←j.coeff,←k.coeff]
  exact ⟨j.reg.fun_add k.reg,funext (term_add j.reg k.reg)⟩

lemma sub (k : Expands q B) : Expands (fun z => p z-q z) (fun n => A n-B n) := by
  rw [←j.coeff,←k.coeff]
  exact ⟨j.reg.fun_sub k.reg,funext (term_sub j.reg k.reg)⟩

lemma scale (a : ℝ) : Expands (fun z => a*p z) (fun n => a*A n) := by
  rw [←j.coeff]
  exact ⟨analyticAt_const.fun_mul j.reg,funext (term_scale a j.reg)⟩

lemma shift (m : ℕ) : Expands (fun z => z^m*p z) (offset m A) := by
  rw [←j.coeff]
  exact ⟨(analyticAt_id.pow m).mul j.reg,funext (term_shift m j.reg)⟩

lemma mul (k : Expands q B) : Expands (fun z => p z*q z) (convolution A B) := by
  rw [←j.coeff,←k.coeff]
  exact ⟨j.reg.fun_mul k.reg,funext (term_mul j.reg k.reg)⟩

lemma delta : Expands (dilate p) (weight A) := by
  rw [←j.coeff]
  exact ⟨analyticAt_id.mul j.reg.deriv,funext (term_dilate j.reg)⟩

end Expands

lemma dot_delta (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) :
    ∀ᶠ u in 𝓝[≠] (0:ℝ), dilate (fun z => ⟪X z,Y z⟫) u =
      ⟪euler X u,Y u⟫+⟪X u,euler Y u⟫ := by
  filter_upwards [hx.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hy.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with u j₁ j₂
  have hd := j₁.differentiableAt.hasDerivAt.inner ℝ j₂.differentiableAt.hasDerivAt
  rw [dilate,hd.deriv,euler,euler,real_inner_smul_left,real_inner_smul_right]
  ring

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
