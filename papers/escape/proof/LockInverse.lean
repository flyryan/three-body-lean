import LockMixed

namespace Three.Locked
noncomputable section
open Filter Topology
variable {f g : Curve} {x y u v p q d e : ℝ}

namespace Mixed

lemma inv (a : Mixed f x p u d) (n : x≠0) :
    Mixed (fun t s=>(f t s)⁻¹) x⁻¹ (-p/x^2) (-u/x^2) (-d/x^2+2*p*u/x^3) := by
  obtain ⟨i,h,j,k⟩:=a.right
  have r:=a.left_ne n
  refine ⟨by simp only [a.at0],?_,fun t=> -i t/(f t 0)^2,
    by simp only [a.at0,h],?_,?_⟩
  · convert! a.left.inv r.self_of_nhds using 1
    rw [a.at0]
  · convert! j.neg.div (a.left.pow 2) (pow_ne_zero _ r.self_of_nhds) using 1
    norm_num [a.at0,h]
    field_simp
  · filter_upwards [k,r] with t z w
    convert! z.inv w using 1

lemma root (a : Mixed f x p u d) (n : 0<x) :
    Mixed (fun t s=>Real.sqrt (f t s)) (Real.sqrt x) (p/(2*Real.sqrt x))
      (u/(2*Real.sqrt x)) (d/(2*Real.sqrt x)-p*u/(4*(Real.sqrt x)^3)) := by
  obtain ⟨i,h,j,k⟩:=a.right
  have r:=a.left_ne n.ne'
  have c:=a.left.sqrt r.self_of_nhds
  have b : 0<Real.sqrt x:=Real.sqrt_pos.mpr n
  refine ⟨by simp only [a.at0],?_,fun t=>i t/(2*Real.sqrt (f t 0)),
    by simp only [a.at0,h],?_,?_⟩
  · simpa only [a.at0] using c
  · convert! j.div (c.const_mul 2) (by simpa only [a.at0] using
      (mul_pos zero_lt_two b).ne') using 1
    simp only [a.at0,h]
    field_simp
    ring
  · filter_upwards [k,r] with t z w
    exact z.sqrt w

end Mixed

def rho (k z l : ℝ) := k⁻¹*Real.sqrt (k^2*(z^2+l^2))

lemma rho_sq (z l : ℝ) {k : ℝ} (n : k≠0) :
    rho k z l ^2=z^2+l^2 := by
  rw [rho,mul_pow,Real.sq_sqrt (by positivity)]
  field_simp

lemma rho_base {z k : ℝ} (h : 0<k*z) : rho k z 0=z := by
  have n : k≠0 := left_ne_zero_of_mul h.ne'
  rw [rho,zero_pow (by decide : 2≠0),add_zero,←mul_pow,Real.sqrt_sq h.le]
  exact inv_mul_cancel_left₀ n z

lemma rho_ne {z l k : ℝ} (n : k≠0) (h : l≠0) : rho k z l ≠0 := by
  intro w
  have c:=rho_sq z l n
  rw [w,zero_pow (by decide : 2≠0)] at c
  exact (by positivity : 0<z^2+l^2).ne c

lemma Mixed.rho {k r : ℝ} (n : k≠0) (c : r=Locked.rho k x y) (w : r≠0)
    (a : Mixed f x p u 0) (b : Mixed g y q v 0) :
    Mixed (fun t s=>Locked.rho k (f t s) (g t s)) r
      ((x*p+y*q)/r) ((x*u+y*v)/r)
      ((p*u+q*v)/r-(x*p+y*q)*(x*u+y*v)/r^3) := by
  have l : k^2*(x^2+y^2)=(k*r)^2 := by rw [c,mul_pow,rho_sq _ _ n]
  have pos : 0<k^2*(x^2+y^2) := l.symm ▸ sq_pos_of_ne_zero (mul_ne_zero n w)
  have h : Real.sqrt (k^2*(x^2+y^2))=k*r := by
    rw [c,Locked.rho,mul_inv_cancel_left₀ n]
  have r₁:=((((a.sqr.add b.sqr).scale (k^2)).root pos).scale k⁻¹)
  refine r₁.values c.symm ?_ ?_ ?_ <;>
    (rw [h]; field_simp)
  ring

lemma Mixed.recip {x y p r : ℝ} (n : r≠0)
    (a : Mixed f r (x/r) (y/r) (p/r-x*y/r^3)) :
    Mixed (fun t s=>(f t s)⁻¹) r⁻¹ (-x/r^3) (-y/r^3)
      (-p/r^3+3*x*y/r^5) := by
  refine (a.inv n).values rfl ?_ ?_ ?_ <;> field_simp
  ring

end
end Three.Locked
