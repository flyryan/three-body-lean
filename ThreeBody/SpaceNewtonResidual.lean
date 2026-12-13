module

public import ThreeBody.SpaceNewtonWeights

/-! # Residual of the candidate position and acceleration polynomials -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

variable {L : Law} {J : Whole} {r δ ε η : ℚ}

def linearZ (J : Whole) (R : ℕ) (g a : Lines) : Lines :=
  let b := weighted J g
  let k : ℤ := (J.den:ℤ)*R
  (subV b.1 (intV k a.1), subV b.2.1 (intV k a.2.1), subV b.2.2 (intV k a.2.2))

lemma linearZ_eq (hj : J.Matches M h) (R : ℕ) (g a : Lines) (x : ℝ) :
    lines (linearZ J R g a) x = ((J.den:ℝ) * h^2) • gravity M (lines g x) -
      ((J.den:ℝ)*R) • lines a x := by
  rw [←weighted_ok hj]
  simp only [linearZ,lines,subV_eq,intV_eq,Int.cast_mul,Int.cast_natCast]
  rfl

lemma gravity_smul (M : Masses) (c : ℝ) (A : Triple3) :
    gravity M (c • A) = c • gravity M A := by
  simp only [gravity,Prod.smul_fst,Prod.smul_snd]
  apply Prod.ext
  · simp only [Prod.smul_fst]
    module
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

lemma linearZ_scaled (hj : J.Matches M h) (hr : 0 < R) (g a : Lines) (x : ℝ) :
    ((J.den:ℝ) * (R:ℝ)^2) •
      (h^2 • gravity M (((R:ℝ)^2)⁻¹ • lines g x) - curve R a x) =
    lines (linearZ J R g a) x := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [gravity_smul,curve,linearZ_eq hj,smul_sub,smul_smul,smul_smul,smul_smul]
  congr 2 <;> field_simp

def linearBound (J : Whole) (R : ℕ) (g a : Lines) : ℚ :=
  (radius (linearZ J R g a) : ℚ) / ((J.den:ℚ)*R^2)

theorem linear_bound (hj : J.Matches M h) (hr : 0 < R) (g a : Lines)
    (hx : x ∈ Icc (0:ℝ) 1) :
    ‖h^2 • gravity M (((R:ℝ)^2)⁻¹ • lines g x) - curve R a x‖ ≤
      (linearBound J R g a:ℝ) := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast hr
  have h₂ : 0 < (J.den:ℝ) := by exact_mod_cast hj.1
  rw [linearBound,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
    Rat.cast_natCast,Rat.cast_natCast,le_div_iff₀ (by positivity),mul_comm,
    ←Real.norm_of_nonneg (show 0 ≤ (J.den:ℝ)*(R:ℝ)^2 by positivity),←norm_smul,
    linearZ_scaled hj hr]
  exact lines_bound _ hx

def discrepancy (L : Law) (R : ℕ) (r δ : ℚ) (l a : Lines) (w : Vec) : ℚ :=
  let j := clear (L.timeScale r)
  r^2 * (L.total * (totalCost R l w / ((R:ℚ)^8*δ^2))) +
    linearBound j R (model l w) a

set_option maxHeartbeats 800000 in
theorem discrepancy_bound (hl : L.Matches M) (hr : 0 < R) (hd : 0 < δ)
    (hδ : δ ≤ ε) (hp : pairChecks R ε l W = true)
    (hx : x ∈ Icc (0:ℝ) 1) (r : ℚ) (a : Lines) :
    ‖(r:ℝ)^2 • M.accel (curve R l x) - curve R a x‖ ≤
      (discrepancy L R r δ l a W:ℝ) := by
  have he := force_cost hr hp (by exact_mod_cast hd : 0 < (δ:ℝ)) (by exact_mod_cast hδ) hx
  let b := ((R:ℝ)^2)⁻¹ • lines (model l W) x
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℝ)^2 • gravity M b) _).trans
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (sq_nonneg _),discrepancy]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,hl.sum]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    change ‖gravity M (pulls (curve R l x)) - gravity M b‖ ≤ _
    exact gravity_lip M he
  exact linear_bound (hl.weights r) hr (model l W) a hx

end Newton

end ThreeBody.Space
