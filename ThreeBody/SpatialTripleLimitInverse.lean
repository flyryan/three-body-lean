module

public import ThreeBody.SpatialTripleLimitHalting

/-! # A sharp Lipschitz bound for the inverse-square force outside a ball -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {X Y : E} {r R : ℝ}

lemma split_force (hx : 0<‖X‖) (hy : 0<‖Y‖) :
    ‖pull X-pull Y‖^2 =
      (1/‖X‖^2-1/‖Y‖^2)^2+(‖X-Y‖^2-(‖X‖-‖Y‖)^2)/(‖X‖^3*‖Y‖^3) := by
  rw [norm_sub_sq_real,norm_sub_sq_real,pull,pull,norm_smul,norm_smul,
    Real.norm_of_nonneg (by positivity : 0≤(‖X‖^3)⁻¹),
    Real.norm_of_nonneg (by positivity : 0≤(‖Y‖^3)⁻¹),
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

lemma inverse_square (hr : 0<r) (ha : r≤a) (hb : r≤b) :
    |1/a^2-1/b^2| ≤ (2/r^3)*|a-b| := by
  have hp := hr.trans_le ha
  have hq := hr.trans_le hb
  have hl : 1/a+1/b≤2/r := by
    rw [show 2/r=1/r+1/r by ring]
    exact add_le_add (one_div_le_one_div_of_le hr ha) (one_div_le_one_div_of_le hr hb)
  have hd : (1/a+1/b)/(a*b)≤2/r^3 := by
    rw [show 2/r^3=(2/r)/(r*r) by ring]
    exact div_le_div₀ (by positivity) hl (by positivity)
      (mul_le_mul ha hb hr.le hp.le)
  rw [show 1/a^2-1/b^2=((1/a+1/b)/(a*b))*(b-a) by field_simp;ring,
    abs_mul,abs_of_pos (by positivity : 0<(1/a+1/b)/(a*b)),abs_sub_comm b a]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem force (hr : 0<r) (hx : r≤‖X‖) (hy : r≤‖Y‖) :
    ‖pull X-pull Y‖ ≤ 2/r^3*‖X-Y‖ := by
  have ha := hr.trans_le hx
  have hb := hr.trans_le hy
  have hs : (‖X‖-‖Y‖)^2≤‖X-Y‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_norm_sub_norm_le X Y) 2
  have hd : 1/(‖X‖^3*‖Y‖^3)≤(2/r^3)^2 := by
    have hh := one_div_le_one_div_of_le (by positivity : 0<r^3*r^3)
      (mul_le_mul (pow_le_pow_left₀ hr.le hx 3) (pow_le_pow_left₀ hr.le hy 3)
        (by positivity) (by positivity))
    exact hh.trans (by field_simp;norm_num)
  have hm := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hs)
  have hh := pow_le_pow_left₀ (abs_nonneg _) (inverse_square hr hx hy) 2
  rw [sq_abs,mul_pow,sq_abs] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [split_force ha hb]
  convert add_le_add hh hm using 1 <;> ring

end TripleLimit
end ThreeBody.Space
