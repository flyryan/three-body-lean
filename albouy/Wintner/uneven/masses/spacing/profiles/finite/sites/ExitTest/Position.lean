module

public import ExitTest.Offsets
public import Horizon.Kinematics

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

def slip (q v : ℝ → Row ι ℝ) (u : Row ι ℝ) (t : ℝ) (i : ι) : V ℝ :=
  fun k => t*(v t i k-u i k) - (q t i k - t*u i k)

variable (s : Separate m I q v u) {t : ℝ}
include s

lemma spot_d (e : t∈I) (z : 0<t) (i : ι) (k : Idx) :
    HasDerivAt (fun y => atScale q y i k) (t⁻¹*slip q v u t i k/t) t := by
  simp only [scaled]
  convert (hasDerivAt_pi.mp (hasDerivAt_pi.mp (s.run.first t e) i) k).fun_div
    (hasDerivAt_id' t) z.ne' using 1
  unfold slip
  field_simp
  ring

lemma radial_rate (e : t∈I) (z : 0<t) (i j : ι) :
    HasDerivAt (fun y => atScale q y j-atScale q y i)
      ((t⁻¹/t) • (slip q v u t j-slip q v u t i)) t := by
  apply hasDerivAt_pi.mpr
  intro k
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  convert (spot_d s e z j k).fun_sub (spot_d s e z i k) using 1
  ring

lemma inverse_rate (e : t∈I) (z : 0<t) (i j : ι) :
    HasDerivAt (fun y => actual m q v u y (R i j))
      (MvPolynomial.aeval (actual m q v u t) (rule (R i j))/t) t := by
  let w:=atScale q t j-atScale q t i
  let h:=slip q v u t j-slip q v u t i
  have d : MvPolynomial.aeval (actual m q v u t) (drop i j)=w ⬝ᵥ h := by
    simp only [drop,gap,map_sum,map_mul,map_sub,MvPolynomial.aeval_X,actual,w,h,
      dotProduct,Pi.sub_apply,slip]
  rw [rule,map_mul,time_eval,map_mul,d,map_neg,map_pow,MvPolynomial.aeval_X]
  by_cases ij : j=i
  · subst j
    simp only [actual,w,sub_self,zero_dotProduct,mul_zero,zero_div]
    exact hasDerivAt_const _ _
  have b : w≠0 := by
    simp only [w,atScale,Pi.smul_apply,←smul_sub]
    exact smul_ne_zero (inv_ne_zero z.ne') (sub_ne_zero.mpr (s.run.apart t e j i ij))
  have g := radial_rate s e z i j
  have a := (Horizon.both_d g g).sqrt (dot_pos b).ne'
  have hp := (len_pos b).ne'
  simp only [len,root_real] at hp
  simp only [actual,len,root_real]
  change HasDerivAt _ (t⁻¹ * (-((√(w ⬝ᵥ w))⁻¹)^3 * (w ⬝ᵥ h)) / t) t
  convert a.fun_inv hp using 1
  change _ = -(((t⁻¹/t) • h ⬝ᵥ w + w ⬝ᵥ ((t⁻¹/t) • h)) / (2*√(w ⬝ᵥ w))) / (√(w ⬝ᵥ w))^2
  rw [smul_dotProduct,dotProduct_smul,dotProduct_comm h w,smul_eq_mul]
  field_simp
  ring

end ExitTest
