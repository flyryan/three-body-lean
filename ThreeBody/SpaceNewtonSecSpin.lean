module

public import ThreeBody.SpaceNewtonSecSample

/-! # Parameter variation of the radial defect from the packed area identity. -/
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

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

lemma area_rate (hf : g.Fence C r₀) (hm : Mild C g) (i : Pair)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let ε := (g.layout.error C.size:ℝ)
    Bound |x-y| (100000*ε) (10^8*ε)
      (gapRadial C.size g i x t) (gapRadial C.size g i y t) := by
  let R := C.size
  have hu (z t : ℝ) : Code.Says g.layout.bits g.layout.stride z t (g.squareCode i)
      (area R g i z t) := by
    have hh := g.area_read i z t
    rw [g.area_scale hf.size i z t] at hh
    exact hh
  have he := code_mixed (L:=g.layout)
    (f₁:=fun z t => (R:ℝ)^2*(2*gapRadial R g i z t))
    hu hf.bits (g.area_test hf.test i) hx hy ht (area_deriv R g i)
  rw [← mul_sub,← mul_sub] at he
  rw [mul_assoc (g.layout.tol:ℝ),mul_assoc (g.layout.tol:ℝ)] at he
  have hd := area_unscale (L:=g.layout) hf.size he
  have hp : (g.layout.places:ℝ) ≤ 100000 := by exact_mod_cast hm.places
  have hs : (g.layout.stride:ℝ) ≤ 256 := by exact_mod_cast hm.stride
  have hu₁ := epsilon g C.size
  have h₁ (w : ℝ) (hw : |w| ≤ 1) :
      |gapRadial R g i w t| ≤ 100000*(g.layout.error C.size:ℝ) := by
    rw [mul_comm]
    exact (g.area_jet hf.size hf.bits hf.test i hw ht).1.trans
      (mul_le_mul_of_nonneg_left hp hu₁)
  refine scal (h₁ _ hx) (h₁ _ hy) (hd.trans ?_)
  rw [mul_comm (10^8:ℝ),mul_assoc _ (10^8:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hu₁
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul hs hp (by positivity) (by norm_num)).trans (by norm_num)) (abs_nonneg _)

end Ribbon.Sec

end Newton

end ThreeBody.Space
