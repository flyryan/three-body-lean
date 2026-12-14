module

public import ThreeBody.SpaceNewtonSecScreen

/-! # Sensitivity of the squared-length, ratio and inverse-square equations. -/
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

lemma scaled (hr : 0 < R) (hp : 0 < L.bits) (hs : L.stride ≤ 256)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (hw : ∀ x t, Code.Says L.bits L.stride x t A₀ ((R:ℝ)^2*f x t))
    (ha : L.accepts A₀ = true) :
    Bound |x-y| (L.error R) (256*(L.error R:ℝ)) (f x t) (f y t) := by
  refine scal (scaled_test hr hp hx ht (hw x t) ha rfl)
    (scaled_test hr hp hy ht (hw y t) ha rfl) ?_
  have hc := code_secant (f:=fun x t => (R:ℝ)^2*f x t) hw hp ha hx hy ht
  have hh : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)] at hc
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  rw [Layout.error_eq,show (R:ℝ)^2*(256*(L.tol/(R:ℝ)^2)*|x-y|) = L.tol*256*|x-y| by
    field_simp]
  exact hc.trans (by gcongr; exact_mod_cast hs)

lemma gap_sq (hf : g.Fence C r₀) (hm : Mild C g) (i : Pair)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let R := C.size
    let ε := (g.layout.error R:ℝ)
    Bound |x-y| ε (256*ε)
      (‖separation R g i x t‖^2-atScale R (optic g i) x t^2)
      (‖separation R g i y t‖^2-atScale R (optic g i) y t^2) := by
  refine scaled (f:=fun x t => ‖separation C.size g i x t‖^2-atScale C.size (optic g i) x t^2)
    hf.size hf.bits hm.stride hx hy ht ?_ (g.area_test hf.test i)
  intro z u
  have he := g.area_read i z u
  rw [g.area_scale hf.size] at he
  exact he

lemma ratio_res (hf : g.Fence C r₀) (hm : Mild C g) (i : Pair)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let R := C.size
    let e := (g.layout.error R:ℝ)
    let f := pick i g.optics
    let u := atScale R f.distance
    let b := atScale R f.ratio
    let a := atScale R f.factor
    let H := timeValue R g.span
    Bound |x-y| e (256*e) (u x t*b x t-H x) (u y t*b y t-H y) ∧
    Bound |x-y| e (256*e) (u x t*a x t-b x t^2) (u y t*a y t-b y t^2) := by
  let f := pick i g.optics
  have hh := Sheet.lens_test hf.test i
  simp only [Lens.test,Bool.and_eq_true,Lens.compile,Sheet.clockCode] at hh
  let R := C.size
  have hs : 0 < (R:ℝ) := by exact_mod_cast hf.size
  constructor
  · refine scaled (f:=fun x t => atScale R f.distance x t * atScale R f.ratio x t -
      timeValue R g.span x) hf.size hf.bits hm.stride hx hy ht ?_ hh.1.2
    intro z u
    convert (((val_code _ _ _ _ _).prod (val_code _ _ _ _ _)).minus
      ((Code.says_row _).times R)) using 1
    rw [atScale,atScale,timeValue,Int.cast_natCast]
    field_simp; rfl
  refine scaled (f:=fun x t => atScale R f.distance x t * atScale R f.factor x t -
    atScale R f.ratio x t^2) hf.size hf.bits hm.stride hx hy ht ?_ hh.2
  intro z u
  convert (((val_code _ _ _ _ _).prod (val_code _ _ _ _ _)).minus
      (val_code _ _ _ _ _).sq) using 1
  rw [atScale,atScale,atScale]
  field_simp; rfl

end Ribbon.Sec

end Newton

end ThreeBody.Space
