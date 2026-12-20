import PoleJacobiMeasure

/-! Physical distances, forces and exterior potential on the positive chart. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}


lemma scale_len (x : V ℝ) {b : ℝ} (e : 0 < b) : len (b • x) = b*len x := by
  unfold len
  rw [mul_dot,dot_mul,←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq e.le]

lemma Legal.translate (d : p.Legal w) (b : ℝ) :
    p.Y w + b • w.2.1 = w.1⁻¹ • p.leg b w := by
  rw [Y,leg,smul_add,smul_smul,inv_mul_cancel_left₀ d.sign.ne']

lemma Legal.scale (d : p.Legal w) (b : ℝ) :
    len (p.Y w + b • w.2.1) = w.1⁻¹*len (p.leg b w) := by
  rw [d.translate,scale_len _ (inv_pos.mpr d.sign)]

lemma Legal.apart (d : p.Legal w) : (p.triple w.2.1 (p.Y w)).apart := by
  constructor
  · intro h
    exact valid d.base (by rw [←p.first (x:=w.2.1) (y:=p.Y w),h,sub_self])
  constructor
  · intro h
    have t := p.second (x:=w.2.1) (y:=p.Y w)
    rw [h,sub_self,sub_eq_add_neg,←neg_smul,d.translate] at t
    exact smul_ne_zero (inv_ne_zero d.sign.ne') d.good.minus t.symm
  · intro h
    have t := p.third (x:=w.2.1) (y:=p.Y w)
    rw [h,sub_self,d.translate] at t
    exact smul_ne_zero (inv_ne_zero d.sign.ne') d.good.plus t.symm

lemma Legal.pull (d : p.Legal w) (b : ℝ) :
    p.m.pull p.m.m₃ (p.Y w + b • w.2.1) =
      w.1^2 • (p.force b w • p.leg b w) := by
  have h := d.sign.ne'
  change (_ / len (p.Y w + b • w.2.1)^3) • _ = _
  rw [d.scale,d.translate,smul_smul,smul_smul,force]
  congr 1
  rw [mul_pow,inv_pow]
  field_simp

theorem Legal.sum (d : p.Legal w) (u : V ℝ) :
    p.amounts w.2.1 (p.Y w) w.2.2.1 u =
    p.e w.2 + p.ν*(u ⋆₃ u)/2 - w.1*p.U w := by
  rw [amounts,sub_eq_add_neg (p.Y w),←neg_smul,d.scale,d.scale]
  unfold U
  simp only [div_eq_mul_inv,mul_inv,inv_inv,e,energy]
  ring

end
end Three.PoleChart.Site
