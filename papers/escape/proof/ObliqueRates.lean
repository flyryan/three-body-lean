import ObliqueSpin

/-! The derivative at fixed slope and fixed free intercepts. -/
namespace Three.Oblique
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E]
    {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    (h : P.PlanarChart S φ q)
include h


lemma partial_rates :
    let j := φ.comp C
    q.pd (j P.x)=0 ∧ q.pd (j P.r)=0 ∧ q.pd (j P.y)= -q.z ∧ q.pd (j P.d)=1 := by
  simp only [RingHom.comp_apply,h.x,h.r,h.y,h.d,Coordinates.pd,
    (q.deriv 1).add,(q.deriv 1).sub,prodD (q.deriv 1)]
  norm_num [Coordinates.t,Coordinates.s,Coordinates.z,Coordinates.c,Coordinates.d,q.axis]

omit h in
lemma frozen (Q : Body E) (q : Coordinates E) (w : E) :
    motion Q q w (C q.t)=C (q.c*q.t*Q.bend q) ∧
    motion Q q w (C q.z)=C (-(q.t*Q.bend q)) := by
  obtain ⟨-,-,tc,zc,-⟩ := PlanarChart.lower_coords (q:=q) Q
  have dt : q.stream q.t=0 := by norm_num [Coordinates.t,q.along]
  have dz : q.stream q.z=0 := by norm_num [Coordinates.z,q.along]
  have a : q.pd q.t=0 := by norm_num [Coordinates.pd,Coordinates.t,q.axis]
  have b : q.pd q.z=0 := by norm_num [Coordinates.pd,Coordinates.z,q.axis]
  simp only [constant,dt,dz,tc,zc,a,b,map_zero,mul_zero,add_zero,zero_add,and_self]

end
end Three.Oblique
