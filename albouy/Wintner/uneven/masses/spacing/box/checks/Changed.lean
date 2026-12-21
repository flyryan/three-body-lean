import LineBox.Conclusion

/- Deliberately altered certificate inputs. No import of this file in the proof. -/
namespace Altered
open LineBox
open scoped Matrix
set_option maxHeartbeats 100000000

def shift (x : Ball) := {x with c:=x.c+1}
def widen (x : Ball) := {x with r:=x.r+1}
def change (v : Packet) (k : Fin 5) (left : Bool) :=
  {v with samples:=fun i =>
    let q:=v.samples i
    if i=k then (if left then (shift q.1,q.2) else (q.1,widen q.2)) else q}

theorem matched : case1234H0.sample (Packet.tableH row1234 0) true 1=true := by
  decide +kernel

theorem order :
    ({row1234 with labels:=![4,3,2,1]} : Data).short=false := by
  decide +kernel

theorem positions :
    ({row3214 with sites:=row1234.sites} : Data).short=false := by
  decide +kernel

theorem radius :
    ({row1234 with error:=0} : Data).short=false := by
  decide +kernel

theorem overlap :
    ({row1234 with flat:=fun _=>row1234.flat 0} : Data).short=false := by
  decide +kernel

theorem quadratic :
    Packet.prelimH {row1234 with tilt:=fun _=>0} 0=false := by
  decide +kernel

theorem cubic :
    Packet.prelimZ {row1234 with flat:=fun _=>0} 2=false := by
  decide +kernel

theorem denominator :
    away ((1:Ball) / (⟨7,7,true⟩:Ball))=false := by
  decide +kernel

theorem touch :
    away (⟨-11,11,true⟩:Ball)=false := by
  decide +kernel

theorem pitch :
    ({case1234H0 with p:=shift case1234H0.p} : Packet).stage (Packet.tableH row1234 0) true=false := by
  decide +kernel

theorem weight :
    ({case3214Z2 with s:=widen case3214Z2.s} : Packet).stage (Packet.tableZ row3214 2) false=false := by
  decide +kernel

theorem first :
    (change case1234H0 0 true).sample (Packet.tableH row1234 0) true 1=false := by
  decide +kernel

theorem fifth :
    (change case3214Z2 4 false).sample (Packet.tableZ row3214 2) false 5=false := by
  decide +kernel

#print axioms Altered.matched
#print axioms Altered.order
#print axioms Altered.positions
#print axioms Altered.radius
#print axioms Altered.overlap
#print axioms Altered.quadratic
#print axioms Altered.cubic
#print axioms Altered.denominator
#print axioms Altered.touch
#print axioms Altered.pitch
#print axioms Altered.weight
#print axioms Altered.first
#print axioms Altered.fifth
end Altered
