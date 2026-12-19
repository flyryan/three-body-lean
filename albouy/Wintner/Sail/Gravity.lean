module

public import Sail.Directions
public import Horizon.Scale

@[expose] public section
noncomputable section
namespace Sail
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle interaction
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a b₁ c d : ℝ}

def grav (m : ι → ℝ) (q : Row ι ℝ) : ι → ι → ℝ :=
  fun i j => m j * (len (q j-q i))⁻¹^3
def rate (m : ι → ℝ) (q v : Row ι ℝ) : ι → ι → ℝ :=
  fun i j => -3*m j*((v j-v i) ⬝ᵥ (q j-q i)) * (len (q j-q i))⁻¹^5

variable {t : ℝ}

lemma gravity_d (run : Four.Physical m I q v) (e : t∈I) (i j : ι) :
    HasDerivAt (fun s => grav m (q s) i j) (rate m (q t) (v t) i j) t := by
  by_cases h : j=i
  · subst j
    simp only [grav,rate,sub_self,zero_dotProduct,mul_zero,zero_mul]
    exact hasDerivAt_const _ _
  have w := sub_ne_zero.mpr (run.apart _ e j i h)
  have d := (hasDerivAt_pi.mp (run.first _ e) j).fun_sub (hasDerivAt_pi.mp (run.first _ e) i)
  have hsq := (both_d d d).sqrt (dot_pos w).ne'
  have hp := (len_pos w).ne'
  simp only [len,root_real] at hp
  have s := (((hsq.fun_inv hp).fun_pow 3).const_mul (m j))
  simp only [grav,rate,len,root_real]
  convert s using 1
  rw [dotProduct_comm (q t j-q t i) (v t j-v t i)]
  norm_num
  field_simp
  ring

omit [Fintype ι] in
lemma grav_scale (m : ι → ℝ) (q : ℝ → Row ι ℝ) {t : ℝ} (e : 0<t) :
    grav m (atScale q t)=(t^3) • grav m (q t) := by
  ext i j
  have g : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) := (smul_sub t⁻¹ (q t j) (q t i)).symm
  simp only [grav,g,norm_scale _ (inv_pos.mpr e),mul_inv_rev,inv_inv,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype ι] in
lemma rate_scale (m : ι → ℝ) (q v : ℝ → Row ι ℝ) {t : ℝ} (e : 0<t) :
    rate m (atScale q t) (v t)=(t^4) • rate m (q t) (v t) := by
  ext i j
  have g : atScale q t j-atScale q t i=t⁻¹ • (q t j-q t i) := (smul_sub t⁻¹ (q t j) (q t i)).symm
  simp only [rate,g,norm_scale _ (inv_pos.mpr e),mul_inv_rev,inv_inv,dotProduct_smul,
    Pi.smul_apply,smul_eq_mul]
  field_simp

end Sail
