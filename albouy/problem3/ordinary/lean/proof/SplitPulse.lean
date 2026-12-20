import NullLine

namespace Three.ZPlane.Line
noncomputable section
variable {E : Type*} [Field E] [CharZero E] {D : E → E}
  {x u y v p W : E} (l : Line D x u y v)

include l

lemma affine (r : p∈(track l.law).ratios)
    (eq : 2*(x*y)*D p-(u*y+v*x)*p=2*W) (deg : D (D W)=0) :
    -(u*y-v*x)^2 * D p=4*(u*v)*W-2*(u*y+v*x)*D W := by
  have d := l.law
  have e := congrArg D eq
  simp only [d.add,d.sub,prodD d,two d,l.dx,l.dy,l.du,l.dv,zero_mul,zero_add] at e
  have a : 2*(x*y)*D (D p)+(u*y+v*x)*D p-2*(u*v)*p=2*D W := by
    linear_combination e
  have e' := congrArg D a
  simp only [d.add,d.sub,prodD d,two d,l.dx,l.dy,l.du,l.dv,deg,zero_mul,add_zero,zero_add,
    mul_zero] at e'
  have k : 2*(x*y)*D (D (D p))+3*(u*y+v*x)*D (D p)=0 := by
    linear_combination e'
  have n := mul_ne_zero l.nx l.ny
  have m := rat_der d (rat_der d r)
  have qr : x*y∈(track d).ratios :=
    (track d).ratios.mul_mem ((track d).shift_ratio l.dx l.du) ((track d).shift_ratio l.dy l.dv)
  have c : D (D p)=0 := by
    apply (mul_eq_zero.mp (show x*y*D (D p)=0 from ?_)).resolve_left n
    apply l.stationary ((track d).ratios.mul_mem qr m)
    simp only [prodD d,l.dx,l.dy]
    linear_combination (x*y)^2*D (D p)*k
  rw [c] at a
  linear_combination 2*(u*v)*eq - (u*y+v*x)*a

lemma cubic {c t k A : E} (r : p∈(track l.law).ratios)
    (eq : 2*(x*y)*D p-(u*y+v*x)*p=2*W) (dc : D c=t) (dt : D t=0)
    (dk : D k=0) (da : D A=0)
    (der : t*D (D W)-6*k*(u*y+v*x)*t^2=A) : A=0 := by
  have d := l.law
  let q := t*p-2*k*(c*c)
  let B := 4*(x*y)*c*t-(u*y+v*x)*(c*c)
  let H := t*W-k*B
  have qr : q∈(track d).ratios := by
    let R := (track d).ratios
    have rc := (track d).shift_ratio dc dt
    exact R.sub_mem (R.mul_mem ((track d).fixed_ratio dt) r)
      (R.mul_mem (R.mul_mem ((track d).fixed_ratio (two d)) ((track d).fixed_ratio dk))
        (R.mul_mem rc rc))
  have e : 2*(x*y)*D q-(u*y+v*x)*q=2*H := by
    simp only [q,H,B,d.sub,prodD d,dc,dt,two d,dk]
    linear_combination t*eq
  have d4 : D 4=0 := by
    rw [show (4:E)=2+2 by norm_num,d.add,two d,add_zero]
  have m : D (D B)=6*(u*y+v*x)*t^2 := by
    simp only [B,d.sub,d.add,prodD d,l.dx,l.dy,l.du,l.dv,dc,dt,d4,d.zero]
    ring
  have h : D (D H)=A := by
    simp only [H,prodD d,d.sub,dt,dk,zero_mul,zero_add,m]
    linear_combination der
  exact h.symm.trans (l.low qr e (by rw [h,da]))

#print axioms affine
#print axioms cubic
end
end Three.ZPlane.Line
