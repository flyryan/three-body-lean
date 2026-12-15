module

public import ThreeBody.SpatialProfileLimit

/-! # One normalization for both signs and every relative scale -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
def weight (δ t : ℝ) := t^2/(1+|δ| * t^2)
def bias (δ t : ℝ) := weight δ t*δ

lemma bias_range (δ t : ℝ) : bias δ t ∈ Icc (-1:ℝ) 1 := by
  rw [mem_Icc,←abs_le,bias,weight,abs_mul,abs_of_nonneg
    (show 0 ≤ t^2/(1+|δ| * t^2) by positivity),div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity : 0 < 1+|δ| * t^2)).mpr (by linarith)

lemma time_part (δ : ℝ) (ht : 0 < t) : weight δ t/t^2 = 1-|bias δ t| := by
  rw [bias,weight,abs_mul,abs_of_pos (show 0 < t^2/(1+|δ| * t^2) by positivity)]
  have hp : 0 < 1+|δ| * t^2 := by positivity
  field_simp
  ring

/-- The residual divided by the square of the sum of the two scales.
No lower bound on the leading term is required. -/
def residual (Q a δ t r : ℝ) :=
  (t^4*r-Q*(δ*t^2-a)^2)/(1+|δ| * t^2)^2

lemma normalize (Q a δ t r : ℝ) (ht : 0 < t) : residual Q a δ t r =
    (weight δ t)^2*r-Q*(bias δ t-a*(1-|bias δ t|))^2 := by
  rw [←time_part _ ht,bias,weight,residual]
  have hp : 0 < 1+|δ| * t^2 := by positivity
  field_simp

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
