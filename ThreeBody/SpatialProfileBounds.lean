module

public import ThreeBody.SpatialProfileLow

/-! # Converting the time band to the original clock -/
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
def start (a b : ℝ) := √(a/(1+b))
def finish (a b : ℝ) := √(a/(1-b))

lemma segment (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) (hd : 0 < δ) (ht : 0 ≤ t) :
    |δ*t^2-a| ≤ b*(δ*t^2) ↔ √δ*t ∈ Icc (start a b) (finish a b) := by
  have h₁ : 0 < 1+b := by positivity
  have h₂ : 0 < 1-b := sub_pos.mpr hb'
  have hm : 0 ≤ √δ*t := by positivity
  rw [abs_le,mem_Icc,start,finish,Real.sqrt_le_iff,Real.le_sqrt hm (by positivity),
    mul_pow,Real.sq_sqrt hd.le,div_le_iff₀ h₁,le_div_iff₀ h₂]
  constructor
  · rintro ⟨hl,hu⟩
    exact ⟨⟨hm,by linarith only [hl]⟩,by linarith only [hu]⟩
  rintro ⟨⟨_,hl⟩,hu⟩
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

lemma ordered (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    start a b < finish a b :=
  Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left ha
    (sub_pos.mpr hb') (by linarith))

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
