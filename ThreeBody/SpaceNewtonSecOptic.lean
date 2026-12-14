module

public import ThreeBody.SpaceNewtonSecPair

/-! # Quantitative cancellation of the three auxiliary inverse-distance equations. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable {θ ε D₁ D₂ T₁ T₂ H₁ H₂ A₁ A₂ J₁ J₂ : ℝ}

lemma radial_sec (he : 0 ≤ ε) (ht : 0 ≤ θ)
    (hU : Bound θ 32 1 u v) (hD : Bound θ 16 1 D₁ D₂)
    (hu : 1/128 ≤ ‖u‖) (hv : 1/128 ≤ ‖v‖) (hd : 0 ≤ D₁) (hd' : 0 ≤ D₂)
    (h₁ : Bound θ ε (256*ε) (‖u‖^2-D₁^2) (‖v‖^2-D₂^2)) :
    Bound θ (128*ε) (100000*ε) (‖u‖-D₁) (‖v‖-D₂) := by
  have au : 1/128 ≤ ‖u‖+D₁ := by linarith
  have av : 1/128 ≤ ‖v‖+D₂ := by linarith
  have H := h₁.div (hU.length.add hD) (by norm_num : (0:ℝ) < 1/128) au av
  refine (H.weaken ht (by linarith only [he]) (by linarith only [he])).eqs ?_ ?_
  · rw [eq_div_iff (by linarith only [au] : ‖u‖+D₁ ≠ 0)]; ring
  rw [eq_div_iff (by linarith only [av] : ‖v‖+D₂ ≠ 0)]; ring

lemma ratio_sec (he : 0 ≤ ε) (ht : 0 ≤ θ)
    (hU : Bound θ 32 1 u v)
    (hu : 1/128 ≤ ‖u‖) (hv : 1/128 ≤ ‖v‖)
    (hd : Bound θ (128*ε) (100000*ε) (‖u‖-D₁) (‖v‖-D₂))
    (hb : Bound θ 1 1 T₁ T₂)
    (h₂ : Bound θ ε (256*ε) (D₁*T₁-H₁) (D₂*T₂-H₂)) :
    Bound θ (20000*ε) (20000000*ε) (T₁-H₁/‖u‖) (T₂-H₂/‖v‖) := by
  have H := ((hd.mul hb).add h₂).div hU.length (by norm_num : (0:ℝ) < 1/128) hu hv
  refine (H.weaken ht (by linarith only [he]) (by linarith only [he])).eqs ?_ ?_
  · have h : ‖u‖ ≠ 0 := by linarith only [hu]
    field_simp; ring
  have h : ‖v‖ ≠ 0 := by linarith only [hv]
  field_simp; ring

theorem force_sec (he : 0 ≤ ε) (ht : 0 ≤ θ)
    (hU : Bound θ 32 1 u v) (hD : Bound θ 16 1 D₁ D₂)
    (hu : 1/128 ≤ ‖u‖) (hv : 1/128 ≤ ‖v‖) (hd : 0 ≤ D₁) (hd' : 0 ≤ D₂)
    (hH : Bound θ 1 1 H₁ H₂) (hT : Bound θ 1 1 T₁ T₂) (hA : Bound θ 1 1 A₁ A₂)
    (h₁ : Bound θ ε (256*ε) (‖u‖^2-D₁^2) (‖v‖^2-D₂^2))
    (h₂ : Bound θ ε (256*ε) (D₁*T₁-H₁) (D₂*T₂-H₂))
    (h₃ : Bound θ ε (256*ε) (D₁*A₁-T₁^2) (D₂*A₂-T₂^2)) :
    Bound θ (10^13*ε) (10^16*ε)
      (A₁ • u - H₁^2 • pull u) (A₂ • v - H₂^2 • pull v) := by
  have hx := radial_sec he ht hU hD hu hv hd hd' h₁
  have hb := ratio_sec he ht hU hu hv hx hT h₂
  have H := hT.add (hH.div hU.length (by norm_num : (0:ℝ) < 1/128) hu hv)
  have hy := ((hx.mul hA).add h₃).add (hb.mul H)
  have hz := (hy.div hU.length (by norm_num : (0:ℝ) < 1/128) hu hv).smul hU
  refine (hz.weaken ht (by linarith only [he]) (by linarith only [he])).eqs ?_ ?_
  · have h : ‖u‖ ≠ 0 := by linarith only [hu]
    rw [pull,smul_smul,← sub_smul]
    congr 1
    field_simp
    ring
  have h : ‖v‖ ≠ 0 := by linarith only [hv]
  rw [pull,smul_smul,← sub_smul]
  congr 1
  field_simp
  ring

end Ribbon.Sec

end Newton

end ThreeBody.Space
