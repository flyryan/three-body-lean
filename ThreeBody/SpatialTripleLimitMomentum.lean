module

public import ThreeBody.SpatialTripleLimitTriangle

/-! # A rational circle of velocities preserving both momenta and the energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

variable (hg : 0<G)

lemma balance (a b : ℝ) : (masses G hg).center (speed a b)=0 := by
  rw [Masses.center]
  have hh : here.1+here.2.1+here.2.2=0 := by
    ext i
    fin_cases i <;> norm_num [here]
  simp only [speed,masses,one_smul,mirror,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd]
  rw [show here.2.2= -(here.1+here.2.1) by exact eq_neg_of_add_eq_zero_right hh]
  module

lemma spin (a b : ℝ) (x y : E) : (masses G hg).angular here (speed a b) x y=0 := by
  simp only [Masses.angular,Masses.relative,components,masses,mirror,speed,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,inner_add_left,
    real_inner_smul_left,Real.inner_apply]
  ring

lemma rate (a b : ℝ) : (masses G hg).relative here (speed a b)= -18*a := by
  simp only [Masses.relative,PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [Masses.total,masses,here,speed,mirror,Real.inner_apply]
  ring

lemma kinetic (a b : ℝ) : (masses G hg).spread (speed a b)=18*(a^2+b^2) := by
  simp only [Masses.spread,Masses.relative,PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [Masses.total,masses,here,speed,mirror,Real.inner_apply]
  ring

lemma energy (hs : a^2+b^2=1) :
    (masses G hg).energyOf here (speed a b)=9-G/√2 := by
  rw [Masses.energyOf,kinetic,gravity,hs]
  ring

lemma sign (hle : G≤9*√2) (hs : a^2+b^2=1) :
    0≤(masses G hg).energyOf here (speed a b) := by
  rw [energy hg hs]
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hle)

end TripleLimit
end ThreeBody.Space
