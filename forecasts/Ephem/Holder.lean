module

public import Ephem.Circle

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

def cusp (x:ℝ):=x*√x

lemma cube_majorant (hb:0≤b) (h:b≤a) :
    |a-b|^3 ≤ (cusp a-cusp b)^2:=by
  have ha:=hb.trans h
  have hv:=sub_nonneg.mpr h
  have hm:=mul_nonneg hv (Real.sqrt_nonneg a)
  have hz:(a-b)*√a≤cusp a-cusp b:=by
    rw [cusp,cusp]
    linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hb]
  rw [abs_of_nonneg hv]
  refine le_trans ?_ (pow_le_pow_left₀ hm hz 2)
  rw [mul_pow,Real.sq_sqrt ha,pow_succ]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ hb) (sq_nonneg _)

lemma cube_abs (ha:0≤a) (hb:0≤b) :
    |a-b|^3 ≤ (cusp a-cusp b)^2:=by
  rcases le_total b a with h|h
  · exact cube_majorant hb h
  rw [abs_sub_comm,sub_sq_comm]
  exact cube_majorant ha h

lemma Disk.cusp_rate (e:Disk p q) (u:ℝ):
    HasDerivAt (fun x=>cusp (radius p q x))
      (3/2*√(radius p q u)*sine p q u) u:=by
  have x:=e.pos u
  have z:=Real.sqrt_pos.2 x
  have h:=radius_rate p q u
  convert! h.mul (h.sqrt x.ne') using 1
  field_simp
  rw [Real.sq_sqrt x.le]
  ring

lemma Disk.cusp_bound (e:Disk p q) (u:ℝ):
    |3/2*√(radius p q u)*sine p q u| ≤ (3/2*√2)*radius p q u:=by
  have x:=e.pos u
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt x.le,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  linarith only [mul_le_mul_of_nonneg_left (e.chord u) x.le]

lemma Disk.holder_le (e:Disk p q) (h:u≤v):
    |radius p q v - radius p q u|^3 ≤ 9/2*(mean p q v-mean p q u)^2:=by
  have b:=displacement (m:=fun r=>cusp (radius p q r)) (g₀:=fun r=> -(3/2*√2)*mean p q r) h
    (by
      intro x _
      exact ⟨_,_,e.cusp_rate x,(mean_rate p q x).const_mul _,
        by rw [neg_mul,neg_neg,Real.norm_eq_abs];exact e.cusp_bound x⟩)
  rw [Real.norm_eq_abs] at b
  have k:=pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs,show -(3/2*√2)*mean p q u - -(3/2*√2)*mean p q v =
    (3/2*√2)*(mean p q v-mean p q u) by ring,mul_pow,mul_pow,Real.sq_sqrt
      (by norm_num : (0:ℝ)≤2)] at k
  exact (cube_abs (e.pos v).le (e.pos u).le).trans (k.trans (by apply le_of_eq;ring))

/-- Uniform in eccentricity, with no factor involving inverse periapsis. -/
theorem Disk.holder (e:Disk p q) (u v:ℝ):
    |radius p q v - radius p q u|^3 ≤ 9/2*(mean p q v-mean p q u)^2:=by
  rcases le_total u v with h|h
  · exact e.holder_le h
  rw [abs_sub_comm,sub_sq_comm]
  exact e.holder_le h

end Ephem
