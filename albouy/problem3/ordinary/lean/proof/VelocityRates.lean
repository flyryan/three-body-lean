import VelocitySpin

namespace Three.ZPlane.Body
noncomputable section
open Polynomial UV
variable {K E : Type*} [Field K] [Field E]
  {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}

lemma lift_fx (P : Body K) (j : K →+* E) : j P.fx=(P.map j).fx := by
  simp only [fx,tri,attract,ξ,Body.map,Function.comp_apply,map_div₀,map_pow,map_mul,map_add]
lemma lift_fr (P : Body K) (j : K →+* E) : j P.fr=(P.map j).fr := by
  simp only [fr,tri,attract,ξ,Body.map,Function.comp_apply,map_div₀,map_pow,map_mul,map_add]
lemma lift_speed (P : Body K) (j : K →+* E) : j P.speed=(P.map j).speed := by
  simp only [speed,potential,tri,Body.map,Function.comp_apply,map_div₀,map_mul,map_add,map_ofNat]

namespace PlanarChart
variable (h : P.PlanarChart S φ q)
include h

lemma wedge_sky : sky φ q.t P.wedge=C (q.t^2)*X := by
  simp only [wedge,sky,map_sub,map_mul,at_c,at_u,at_v,RingHom.comp_apply,h.x,h.r,h.z,
    map_add,map_mul,map_pow];ring
lemma pair_sky : sky φ q.t P.pairing=C q.s*(C q.t*X) := by
  simp only [pairing,sky,map_add,map_mul,at_c,at_u,at_v,RingHom.comp_apply,h.y,h.d,h.z,
    map_sub];ring

omit h in
lemma lower_coords (Q : Body E) :
    Q.lower q q.c=0 ∧ Q.lower q q.d= -(Q.speed*q.c) ∧
      Q.lower q q.t=q.c*q.t*Q.bend q ∧ Q.lower q q.z= -(q.t*Q.bend q) ∧
      Q.lower q q.s=q.t*(Q.speed-q.d*Q.bend q) := by
  norm_num [lower,Coordinates.c,Coordinates.d,Coordinates.t,Coordinates.z,Coordinates.s,
    Coordinates.pd,Coordinates.pt,Coordinates.ps,Coordinates.pz,q.axis]

lemma rates :
    let j := φ.comp C
    let W := P.map j
    W.lower q (j P.x)=0 ∧ W.lower q (j P.r)=0 ∧
    W.lower q (j P.y)=W.speed*(q.t+q.z*q.c) ∧ W.lower q (j P.d)= -(W.speed*q.c) := by
  let W := P.map (φ.comp C)
  have f := W.lowerLaw q
  obtain ⟨a,b,c,d,e⟩ := lower_coords (q:=q) W
  change W.lower q (φ (C P.x))=0 ∧ W.lower q (φ (C P.r))=0 ∧
    W.lower q (φ (C P.y))=W.speed*(q.t+q.z*q.c) ∧ W.lower q (φ (C P.d))= -(W.speed*q.c)
  rw [h.x,h.r,h.y,h.d,f.add,f.sub,prodD f,prodD f,a,b,c,d,e]
  exact ⟨rfl,by ring,by ring,rfl⟩

lemma free_rates :
    let j := φ.comp C
    q.stream (j P.x)=q.t ∧ q.stream (j P.r)=q.z*q.t ∧
    q.stream (j P.y)= -(q.z*q.s) ∧ q.stream (j P.d)=q.s := by
  simp only [RingHom.comp_apply,h.x,h.r,h.y,h.d,q.law.add,q.law.sub,prodD q.law]
  norm_num [Coordinates.t,Coordinates.s,Coordinates.z,Coordinates.c,Coordinates.d,q.along]

end PlanarChart
end
end Three.ZPlane.Body
