import NullEnd

/-! Commuting coordinate derivatives and the free motion on the
projectivized leading cone. Indices run through c,d,t,s,z, in that order. -/
namespace Three.ZPlane
noncomputable section

structure Coordinates (E : Type*) [Field E] where
  v : Fin 5 → E
  p : Fin 5 → E → E
  deriv : ∀ i, Law (p i)
  axis : ∀ i j, p i (v j) = if i=j then 1 else 0
  comm : ∀ i j r, p i (p j r)=p j (p i r)

namespace Coordinates
variable {E : Type*} [Field E] (q : Coordinates E)

abbrev c := q.v 0
abbrev d := q.v 1
abbrev t := q.v 2
abbrev s := q.v 3
abbrev z := q.v 4
abbrev pc := q.p 0
abbrev pd := q.p 1
abbrev pt := q.p 2
abbrev ps := q.p 3
abbrev pz := q.p 4
def stream (x : E) := q.t*q.pc x + q.s*q.pd x
lemma law : Law q.stream :=
  ((q.deriv 0).scale q.t).plus ((q.deriv 1).scale q.s)

def jet (n g : E) : Top E :=
  ⟨q.c,q.d,q.t,q.s,q.z,n,g,q.pc g,q.pd g,q.pt g,q.ps g,q.pz g⟩

def constant (a : E) := ∀ i, q.p i a=0
lemma still {a : E} (h : q.constant a) : q.stream a=0 := by
  simp [stream, pc, pd, h 0, h 1]

lemma along (i : Fin 5) : q.stream (q.v i)=
    q.t*(if i=0 then 1 else 0)+q.s*(if i=1 then 1 else 0) := by
  simp only [stream,pc,pd,q.axis,eq_comm]

lemma transport {g : E} (dg : q.stream g=0) (i : Fin 5) :
    q.stream (q.p i g)= -(if i=2 then 1 else 0)*q.pc g -
      (if i=3 then 1 else 0)*q.pd g := by
  have e := congrArg (q.p i) dg
  simp only [stream,t,s,pc,pd,(q.deriv i).add,prodD (q.deriv i),q.axis,
    (q.deriv i).zero,q.comm i 0,q.comm i 1] at e
  unfold stream t s pc pd
  linear_combination e

lemma free {g n : E} (dg : q.stream g=0) (dn : q.stream n=0) :
    (q.jet n g).Free q.stream := by
  refine ⟨q.law,?_,?_,?_,?_,?_,dn,dg,?_,?_,?_,?_,?_,dg⟩ <;>
    norm_num [jet,c,d,t,s,z,pc,pd,pt,ps,pz,q.along,q.transport dg]

lemma transverse {g n : E} (h : (q.jet n g).gc=0) :
    (q.jet n g).frame q.pc := by
  change q.p 0 g=0 at h
  unfold Top.frame
  norm_num [jet,t,s,z,pc,pt,ps,pz,q.axis,q.comm 0 2,q.comm 0 3,q.comm 0 4,
    h,(q.deriv 2).zero,(q.deriv 3).zero,(q.deriv 4).zero]

end Coordinates
end
end Three.ZPlane
