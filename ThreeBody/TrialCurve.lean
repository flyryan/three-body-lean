module

public import ThreeBody.BrakeTrial

/-! # Comparison with a moving test curve at a regular time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

variable {k l d h : ℝ}

lemma ray_pressure {x y u v : E} (hx : D.Regular x y) (hv : h ≤ D.V x y)
    (hu : D.Regular u v) (hb : 0 < k) (hz : D.V u v * k^2 ≤ h*k) :
    h*k^2 ≤ (D.force x y).Q u v := by
  have he := (mul_le_mul_iff_left₀ hb).mp (show D.V u v*k*k ≤ h*k by
    rw [mul_assoc,← pow_two];exact hz)
  obtain ⟨hr,hs⟩ := resize hu (inv_pos.mpr hb)
  rw [div_inv_eq_mul] at hs
  have hh := D.defect_nonneg hx hr
  rw [Euler.defect,hs] at hh
  have hg : h ≤ (D.force x y).Q (k⁻¹ • u) (k⁻¹ • v) := by linarith only [hh,hv,he]
  have haa : (D.force x y).Q (k⁻¹ • u) (k⁻¹ • v) = (D.force x y).Q u v / k^2 := by
    simp only [Form.Q,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
      real_inner_smul_right,div_eq_mul_inv,inv_pow]
    ring
  rw [haa] at hg
  exact (le_div_iff₀ (pow_pos hb 2)).mp hg

def trialPrimitive (t k l d h s : ℝ) :=
  (h-k-l*t^2)*s + ((l+d)/3)*s^3

lemma trialPrimitive_deriv (t k l d h s : ℝ) : HasDerivAt (trialPrimitive t k l d h)
    (h-(k+l*(t^2-s^2))+d*s^2) s := by
  convert! ((hasDerivAt_id' s).const_mul (h-k-l*t^2)).add
    (((hasDerivAt_id' s).pow 3).const_mul ((l+d)/3)) using 1
  ring

lemma trialPrimitive_final (ht : 0 < t) (hp : 0 ≤ trialPrimitive t k l d h t) :
    3*k+(2*l-d)*t^2 ≤ 3*h := by
  apply le_of_mul_le_mul_right _ ht
  unfold trialPrimitive at hp
  linarith only [hp]

lemma Arc.test_deriv (H : Arc D T P) (ht : t ∈ Ioo 0 T)
    {x y : ℝ → E} {u w : E} (hu : HasDerivAt x u t) (hw : HasDerivAt y w t)
    (he : P.h D 0 = -h) (hv : ‖u‖^2+‖w‖^2 ≤ d)
    (hl : k ≤ (D.force (P.x t) (P.y t)).Q (x t) (y t)) :
    ∃ a, HasDerivAt (fun s => P.radial s-(P.tensor s).Q (x s) (y s)) a t ∧
      k-d-h ≤ a := by
  have hs := Ioo_subset_Ico_self ht
  have hn := H.speed hs
  rw [he,Path.energy2] at hn
  have hj := (H.radial_deriv hs).sub ((H.fan.jet ht).pair hu hw)
  rw [Form.flow_eval,Euler.matrix_zero,he] at hj
  refine ⟨_,hj,?_⟩
  have hx := sq_nonneg ‖(P.tensor t).X (x t) (y t) - u‖
  have hy := sq_nonneg ‖(P.tensor t).Y (x t) (y t) - w‖
  rw [norm_sub_sq_real] at hx hy
  linarith only [hx,hy,hv,hl,hn,sq_nonneg ‖P.v t‖,sq_nonneg ‖P.w t‖]

end ThreeBody.Brake
