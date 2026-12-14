module

public import ThreeBody.SpaceNewtonSecDrive

/-! # From all eighteen signed polynomial checks to a parameter bound on the physical residual. -/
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

lemma vector_sec {P₀ : ℝ → ℝ → E} {c₀ : Cipher}
    (hu : ∀ x t, Read3 L x t c₀ (P₀ x t)) (hp : 0 < L.bits)
    (hpass : vectorPass L.screen c₀ = true) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    ‖P₀ x t-P₀ y t‖ ≤ 3*((L.tol:ℝ)*L.stride*|x-y|) := by
  simp only [vectorPass,Bool.and_eq_true] at hpass
  have h₁ := code_secant (f:=fun z a => P₀ z a 0) (fun z a => (hu z a).1) hp hpass.1.1 hx hy ht
  have h₂ := code_secant (f:=fun z a => P₀ z a 1) (fun z a => (hu z a).2.1) hp hpass.1.2 hx hy ht
  have h₃ := code_secant (f:=fun z a => P₀ z a 2) (fun z a => (hu z a).2.2) hp hpass.2 hx hy ht
  refine (norm_le_abs _).trans ?_
  change |P₀ x t 0-P₀ y t 0|+|P₀ x t 1-P₀ y t 1|+|P₀ x t 2-P₀ y t 2| ≤ _
  linarith

lemma balance_sec (hf : g.Fence C r₀) (hm : Mild C g) (hl : C.model.Matches M₀)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let R := C.size
    let e := fun z => gravity M₀ (g.drive R z t) - g.bend R z t
    ‖e x - e y‖ ≤ 768*(g.layout.error R:ℝ)*|x-y| := by
  let k := C.size
  let s : ℝ := (clear C.model).den * (k:ℝ)^2
  let P := fun z a => gravity M₀ (g.drive k z a) - g.bend k z a
  let U := fun z a => s • P z a
  have h (z a : ℝ) : Read g.layout z a (g.defect C.model k) (U z a) :=
    g.defect_read hf.size hl z a
  obtain ⟨e₁,e₂,e₃⟩ := Sheet.vector_test hf.test
  have ha : ‖U x t-U y t‖ ≤ 3*((g.layout.tol:ℝ)*g.layout.stride*|x-y|) :=
    join_bound (vector_sec (P₀:=fun z a => (U z a).1) (fun z a => (h z a).1) hf.bits e₁ hx hy ht)
      (vector_sec (P₀:=fun z a => (U z a).2.1) (fun z a => (h z a).2.1) hf.bits e₂ hx hy ht)
      (vector_sec (P₀:=fun z a => (U z a).2.2) (fun z a => (h z a).2.2) hf.bits e₃ hx hy ht)
  have hd : 1 ≤ ((clear C.model).den:ℝ) := by exact_mod_cast clear_positive _
  have hk : 0 < (k:ℝ) := by exact_mod_cast hf.size
  have hs : (k:ℝ)^2 ≤ s := le_mul_of_one_le_left (sq_nonneg _) hd
  rw [show U x t-U y t = s • (P x t-P y t) by rw [smul_sub],norm_smul,
    Real.norm_of_nonneg ((sq_nonneg _).trans hs)] at ha
  change ‖P x t-P y t‖ ≤ 768*(g.layout.error k:ℝ)*|x-y|
  rw [Layout.error_eq]
  apply le_of_mul_le_mul_left _ (pow_pos hk 2)
  rw [show (k:ℝ)^2 * (768*(g.layout.tol/(k:ℝ)^2)*|x-y|) =
      3*((g.layout.tol:ℝ)*256*|x-y|) by field_simp; ring]
  exact (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans
    (ha.trans (by gcongr;exact_mod_cast hm.stride))

def res (M : Masses) (g : Sheet) (R : ℕ) (x t : ℝ) : Triple3 :=
  (timeValue R g.span x)^2 • M.accel (g.run R x t) - g.bend R x t

theorem defect (hf : g.Fence C r₀) (hm : Mild C g) (hl : C.model.Matches M₀)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    ‖res M₀ g C.size x t - res M₀ g C.size y t‖ ≤ 10^20*(g.layout.error C.size:ℝ)*|x-y| := by
  let R := C.size
  let F := fun z => g.drive R z t - (timeValue R g.span z)^2 • pulls (g.run R z t)
  let J := fun z => gravity M₀ (g.drive R z t) - g.bend R z t
  have he (z : ℝ) : res M₀ g R z t = J z - gravity M₀ (F z) := by
    unfold F J res
    rw [← gravity_sub,gravity_smul]
    change _ - _ = _ - (_ - _ • M₀.accel _)
    abel
  have hu : ‖J x-J y‖ ≤ 768*(g.layout.error R:ℝ)*|x-y| := balance_sec hf hm hl hx hy ht
  have hv : ‖gravity M₀ (F x)-gravity M₀ (F y)‖ ≤
      12*(10^16*(g.layout.error R:ℝ)*|x-y|) := by
    refine (gravity_lip M₀ (drive_sec hf hm hx hy ht)).trans ?_
    have h := epsilon g R
    apply mul_le_mul_of_nonneg_right _ (by change 0 ≤ 10^16*(g.layout.error R:ℝ)*|x-y|;positivity)
    rw [← hl.sum]
    exact_mod_cast hm.total
  rw [he,he,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add hu hv).trans ?_)
  change _ ≤ 10^20*(g.layout.error R:ℝ)*|x-y|
  linarith only [mul_nonneg (epsilon g R) (abs_nonneg (x-y))]

end Ribbon.Sec

end Newton

end ThreeBody.Space
