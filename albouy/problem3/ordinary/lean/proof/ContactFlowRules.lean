import ContactRowsValues

/-! Two polynomial derivations after clearing a common scalar. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096


omit [CharZero K] in
lemma const (d : Law D) (c : ℤ) : D (c:K)=0 := intCast_mem d.ker c

omit [CharZero K] in
lemma pow (d : Law D) (u : K) (i : ℕ) : D (u^i)=(i:K)*u^(i-1)*D u := by
  cases i with
  | zero => simp [d.one]
  | succ i =>
    rw [powerD d,Nat.cast_succ,Nat.add_sub_cancel]

structure RulesX (x C s A b h : K) (D : K → K) : Prop where
  law : Law D
  dx : D x=
    evalAt x [0,8,16,8]*(C)
  dC : D C=
    evalAt x [0,-4,-4]*(1)+
    evalAt x [0,12,12]*(A)+
    evalAt x [0,4,4]*(C^2)
  ds : D s=
    evalAt x [0,4,8,4]*(b)+
    evalAt x [0,4,4]*(C*s)
  dA : D A=
    evalAt x [4,4]*(h)+
    evalAt x [-4,-8,-4]*(s*b)
  db : D b=
    evalAt x [4,-6]*(s*A)+
    evalAt x [-4,-6,-2]*(C*b)
  dh : D h=
    evalAt x [0,0,14,28,14]*(b^2)+
    evalAt x [0,-12,-10,2]*(A)+
    evalAt x [0,-12,-10,2]*(A^2)+
    evalAt x [0,-10,-11]*(s^2*A)+
    evalAt x [-4,2,6]*(C*h)+
    evalAt x [4,16,21,9]*(C*s*b)

structure RulesY (x C s A b h : K) (D : K → K) : Prop where
  law : Law D
  dx : D x=
    evalAt x [0,-8,-8]*(s)
  dC : D C=
    evalAt x [0,-12,-12]*(b)
  ds : D s=
    evalAt x [0,4,4]*(1)+
    evalAt x [0,4,4]*(A)
  dA : D A=
    evalAt x [4,10]*(s*A)+
    evalAt x [-4,-2,2]*(C*b)
  db : D b=
    evalAt x [-4]*(h)+
    evalAt x [4,24]*(s*b)
  dh : D h=
    evalAt x [0,16,22,6]*(b)+
    evalAt x [0,12,24,12]*(A*b)+
    evalAt x [0,2]*(s*h)+
    evalAt x [0,10,10]*(s^2*b)+
    evalAt x [-4,0,-1]*(C*s*A)+
    evalAt x [4,4,1,1]*(C^2*b)


end
end Three.ContactFlow
