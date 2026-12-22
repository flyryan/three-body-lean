import PlanarGapCorrect

/-! The existing force obstruction remains valid with any remainder killed by the three-sign projection. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a n u r : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A


lemma barrier (dn : q.stream n=0) (mem : Regular φ q.t g) (dg : q.stream g=0)
    (reg : Regular φ q.t b)
    (eq : q.t^2*q.stream b=n*(P.map (φ.comp C)).rate q*g-
      (P.map (φ.comp C)).lower q g+r) (clean : average A.σ r=0) :
    n*g=0 := by
  let W := P.map (φ.comp C)
  have free := q.free dg dn
  have y : q.stream (q.t^2*b)=2*W.h*(q.c*q.pd g-q.t*q.ps g)+
      source q W.a W.b W.ρ W.κ n g+r := by
    have z : q.stream (q.t^2)=0 := by rw [pow_two,prodD q.law,A.dt];ring
    rw [prodD q.law,z,zero_mul,zero_add,eq]
    have j := (h.model.good.map (φ.comp C)).resolve q n g
    rw [j]
    unfold source
    have u (i) := h.stroke_eq i n g
    exact congrArg (fun v => 2*W.h*(q.c*q.pd g-q.t*q.ps g)+tri v+r) (funext u)
  have w : q.stream W.h=0 := q.still (h.base _ h.model.h)
  have e : q.stream (average A.σ (q.t^2*b))=0+source q W.a W.b W.ρ W.κ n g := by
    rw [along A,y,add,add,energy A free w,force A h.tests.geom free,clean,add_zero]
  exact h.tests.barrier A free (closed A ((Regular.of_mem (φ.range.pow_mem h.mt 2)).mul reg))
    (h:=0) (fun i => map_zero _) e
    (mem.diff (q.deriv 3) (by norm_num [Coordinates.t,q.axis]) (h.deriv 3))

end
end Three.PlanarGap
