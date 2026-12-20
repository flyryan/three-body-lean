module

public import ParabolicEscape.Control

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
variable {Y:Chart} {G:ℝ→Chart→Chart}

def orbit (U A B Y : Chart) (h:ℝ→Chart) (t:ℝ) :=
  t • U + (t*age t^2) • A - Real.log t • Y + B + leftover h t

def flight (U A Y : Chart) (G:ℝ→Chart→Chart) (h:ℝ→Chart) (t:ℝ) :=
  U+(2/3*age t^2) • A - t⁻¹ • Y + impulse G h t

theorem orbit_deriv (c:Control G a) (b:UnitPath h) (e:∀ s∈Icc 0 a,h s=update G h s)
    (p:0<t) (i:age t∈Ioo 0 a) :
    HasDerivAt (orbit U A B Y h) (flight U A Y G h t) t := by
  have v := (((((hasDerivAt_id' t).smul_const U).add ((first p).smul_const A)).sub
    ((Real.hasDerivAt_log p.ne').smul_const Y)).add_const B).add (position c b e p i)
  rw [one_smul] at v
  exact v

theorem flight_deriv (c:Control G a) (b:UnitPath h) (p:0<t) (i:age t∈Ioo 0 a) :
    HasDerivAt (flight U A Y G h)
      ((-2/9*age t^8) • A + age t^12 • Y + age t^15 • G (age t) (h (age t))) t := by
  have v := ((((second p).smul_const A).const_add U).sub
    ((hasDerivAt_inv p.ne').smul_const Y)).add (acceleration c b p i)
  rwa [neg_smul, sub_neg_eq_add,←inv_pow,←age_six p,←pow_mul] at v

theorem scaled (p:0<t) : age t^6 • orbit U A B Y h t =
    point U A B Y (age t) (h (age t)) := by
  rw [orbit,point,shift,leftover,←neg_neg (Real.log t),←age_log p]
  simp only [smul_add,smul_sub,smul_smul,show age t^6*t=1 by
    rw [mul_comm,age_times p],one_smul]
  rw [←mul_assoc (age t^6) t,mul_comm _ t,age_times p]
  module

end ParabolicEscape
