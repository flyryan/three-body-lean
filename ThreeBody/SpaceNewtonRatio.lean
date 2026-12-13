module

public import ThreeBody.SpaceNewtonPath

/-! # Verifying a reciprocal-cube approximation without a square root -/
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

/-- The computed square of a relative distance is scaled by R². -/
def squareZ (U : Vec) := innerZ U U

def residual (R : ℕ) (qq w : Coeff) :=
  minus (mulZ (mulZ (mulZ qq qq) qq) (mulZ w w)) [(R:ℤ)^8]

lemma residual_eq (R : ℕ) (U : Vec) (p : Coeff) (x : ℝ) :
    ev (residual R (squareZ U) p) x =
      (ev p x * ‖vec U x‖^3)^2 - (R:ℝ)^8 := by
  simp only [residual,minus_ev,mulZ_ev,squareZ,size_eq,ev,Int.cast_pow,Int.cast_natCast]
  ring

lemma lower_square (hr : 0 < R) (ha : ((R:ℝ)*d)^2 ≤ (low (squareZ U):ℝ))
    (hx : x ∈ Icc (0:ℝ) 1) : d ≤ ‖(R:ℝ)⁻¹ • vec U x‖ := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  have h := ha.trans (low_ok _ hx)
  rw [squareZ,size_eq] at h
  rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hp]
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg (norm_nonneg _)))

lemma norm_defect (hu : 0 < ‖u‖) (hy : 0 ≤ y) :
    ‖pull u - y • u‖ * ‖u‖^2 ≤ |(y*‖u‖^3)^2 - 1| := by
  rw [pull,←sub_smul,norm_smul,Real.norm_eq_abs,mul_assoc,←pow_succ']
  have hv : 0 < ‖u‖^3 := by positivity
  rw [←abs_of_pos hv,←abs_mul,abs_of_pos hv]
  rw [show ((‖u‖^3)⁻¹ - y)*‖u‖^3 = 1-y*‖u‖^3 from by rw [sub_mul,inv_mul_cancel₀ hv.ne']]
  rw [abs_sub_comm (1:ℝ),show (y*‖u‖^3)^2-1 = (y*‖u‖^3-1)*(1+y*‖u‖^3) by ring,
    abs_mul]
  have he : 1 ≤ 1+y*‖u‖^3 := le_add_of_nonneg_right (by positivity)
  exact le_mul_of_one_le_right (abs_nonneg _) (he.trans (le_abs_self _))

lemma raised_residual (hr : 0 < R) (U : Vec) (p : Coeff) (x : ℝ) :
    ((R:ℝ)^8)*(((ev p x / R)*‖(R:ℝ)⁻¹ • vec U x‖^3)^2 - 1) =
      ev (residual R (squareZ U) p) x := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [residual_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma reciprocal_error (hr : 0 < R) (hd : 0 < d) (hn : d ≤ ‖(R:ℝ)⁻¹ • vec U x‖)
    (hp : 0 < low p) (hx : x ∈ Icc (0:ℝ) 1)
    (hb : cost (residual R (squareZ U) p) ≤ n) :
    ‖pull ((R:ℝ)⁻¹ • vec U x) - (ev p x / R) • ((R:ℝ)⁻¹ • vec U x)‖ ≤
      (n:ℝ) / ((R:ℝ)^8*d^2) := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast hr
  have h₂ := (show (0:ℝ) < low p by exact_mod_cast hp).trans_le (low_ok p hx)
  have ha := norm_defect (hd.trans_le hn) (div_nonneg h₂.le h₁.le)
  rw [le_div_iff₀ (by positivity)]
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hn 2) (norm_nonneg _)).trans ha)
      (by positivity : 0 ≤ (R:ℝ)^8))
  rw [←abs_of_pos (show 0 < (R:ℝ)^8 by positivity),←abs_mul,raised_residual hr]
  exact (ev_bound _ hx).trans (by exact_mod_cast hb)

end Newton

end ThreeBody.Space
