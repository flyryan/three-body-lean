import PrimitiveRegular

/-! A constant times the reciprocal of a split quadratic root has no primitive of this form. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}


lemma obstruction {v r a e : K} (h : Line D x u y v) (q : r*r=x*y)
    (b : D e=0) (w : r*D a=e) (m : r*a∈(track h.law).ratios) : e=0 := by
  have f : D (D (e*(x*y)))=2*e*u*v := by
    simp only [prodD h.law,h.law.add,h.dx,h.dy,h.du,h.dv,b,h.law.zero]
    ring
  have g : D (D (D (e*(x*y))))=0 := by
    rw [f]
    simp only [prodD h.law,two h.law,b,h.du,h.dv]
    ring
  have t := congrArg D q
  rw [prodD h.law,prodD h.law,h.dx,h.dy] at t
  have k : 2*(x*y)*D (r*a)-(u*y+v*x)*(r*a)=2*(e*(x*y)) := by
    rw [prodD h.law,←q,←w]
    linear_combination r*a*t
  have z := h.low m k g
  rw [f] at z
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right h.nv)).resolve_right
    h.nu)).resolve_left (by norm_num)

lemma edge (M : P.Model ι.range) (l : P.Ray z D) (a : P.u z i≠0) (v : P.v z i≠0) :
    Line D (P.ξ i) (P.u z i) (P.η i) (P.v z i) := by
  refine ⟨l.law,?_,?_,?_,?_,M.good.nx i,M.good.ny i,a,v,separate M z i⟩
  · rw [l.plus,ZPlane.Body.u,ZPlane.Body.l]; ring
  · rw [l.minus,ZPlane.Body.v,ZPlane.Body.m]; ring
  · rw [ZPlane.Body.u,prodD l.law,l.dt,ZPlane.Body.l,l.law.add,prodD l.law,l.da,l.db,l.dz]
    ring
  · rw [ZPlane.Body.v,prodD l.law,l.ds,ZPlane.Body.m,l.law.sub,prodD l.law,l.da,l.db,l.dz]
    ring

lemma ratios (M : P.Model ι.range) (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0) :
    M.cart≤(track l.law).ratios :=
  M.least (l.linear b l.dt (by rw [prodD l.law,l.dz,l.dt];ring)
    (by rw [prodD l.law,l.law.neg,l.dz,l.ds];ring) l.ds)

end
end Three.Primitive
