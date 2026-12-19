import PlaneForce

/-! Both polynomial coefficient tests on the planar energy chart. -/
namespace Three.ZPlane.Body.PlanarChart
noncomputable section
open Polynomial
variable {k K E : Type*} [Field k] [Field K] [Field E] [CharZero K]
  {ι : k →+* K} {S : Subring K} {P : Body K} {φ : K[X] →+* E}
  {q : Coordinates E}

/-- The term of degree one in a cofactor is canceled by one scalar.
The input may have repeated factors. -/
theorem normalize (h : P.PlanarChart ι.range φ q) {g f : E}
    (mem : g∈φ.range) (fin : f∈φ.range) (nz : g≠0) (eq : q.stream g=g*f) :
    ∃ a : K, a≠0 ∧ q.stream (φ (C a))= -(φ (C a)*f) := by
  obtain ⟨p,rfl⟩ := mem
  obtain ⟨u,rfl⟩ := fin
  obtain ⟨D,d,e⟩ := h.flow
  have n : p≠0 := fun v => nz (by rw [v,map_zero])
  have w : p∣D p := ⟨u,h.inj (by rw [e,eq,map_mul])⟩
  obtain ⟨a,b,z⟩ := d.normalize h.model n w
  have v := e (C a*p)
  rw [z,map_zero,map_mul,prodD q.law,eq] at v
  refine ⟨a,b,?_⟩
  apply mul_right_cancel₀ nz
  linear_combination -v

/-- The leading coefficient must vanish if its order is nonzero.
The next coefficient is allowed an arbitrary power of the chart
denominator t. No sign or size condition on the energy occurs. -/
theorem obstruction [CharZero E] (h : P.PlanarChart S φ q) {n g k : E}
    (dn : q.stream n=0) (mem : Regular φ q.t g) (dg : q.stream g=0)
    (reg : Regular φ q.t k)
    (eq : q.t^2*q.stream k=n*(P.map (φ.comp C)).rate q*g-
      (P.map (φ.comp C)).lower q g) : n*g=0 := by
  let W := P.map (φ.comp C)
  let j := q.jet n g
  have free := q.free dg dn
  obtain ⟨A⟩ := h.action
  have even (i) : A.σ i (2*W.h*(q.c*q.pd g-q.t*q.ps g))=
      2*W.h*(q.c*q.pd g-q.t*q.ps g) := by
    have ds := (q.law.neg j.gd).trans (by rw [free.dgd,neg_zero])
    have w : q.stream W.h=0 := q.still (h.base _ h.model.h)
    change A.σ i (2*W.h*(j.c*j.gd-j.t*j.gs))=_
    rw [map_mul,map_mul,map_ofNat,A.preserve w,map_sub,map_mul,map_mul,
      A.along free.dc free.dt,A.preserve free.dgd,A.preserve free.dt,A.along free.dgs ds]
    rfl
  have f : q.stream (q.t^2*k)=2*W.h*(q.c*q.pd g-q.t*q.ps g)+
      source q W.a W.b W.ρ W.κ n g := by
    have z : q.stream (q.t^2)=0 := by rw [pow_two,prodD q.law,A.dt];ring
    rw [prodD q.law,z,zero_mul,zero_add,eq]
    have r := (h.model.good.map (φ.comp C)).resolve q n g
    rw [r]
    unfold source
    have a (i) := h.stroke_eq i n g
    exact congrArg (fun v => 2*W.h*(q.c*q.pd g-q.t*q.ps g)+tri v) (funext a)
  exact h.tests.barrier A free ((Regular.of_mem (φ.range.pow_mem h.mt 2)).mul reg)
    even f (mem.diff (q.deriv 3) (by norm_num [Coordinates.t,q.axis]) (h.deriv 3))

end
end Three.ZPlane.Body.PlanarChart
