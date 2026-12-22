import ContactFlowFinal

/-! Partial frame equations in the scaled derivations. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

def vXx (x C : K) :=
    evalAt x [0,8,16,8]*(C)

def vXC (x C A : K) :=
    evalAt x [0,-4,-4]*(1)+
    evalAt x [0,12,12]*(A)+
    evalAt x [0,4,4]*(C^2)

def vXs (x C s b : K) :=
    evalAt x [0,4,8,4]*(b)+
    evalAt x [0,4,4]*(C*s)

def vXA (x s b h : K) :=
    evalAt x [4,4]*(h)+
    evalAt x [-4,-8,-4]*(s*b)

def vXb (x C s A b : K) :=
    evalAt x [4,-6]*(s*A)+
    evalAt x [-4,-6,-2]*(C*b)

def vXh (x C s A b h : K) :=
    evalAt x [0,0,14,28,14]*(b^2)+
    evalAt x [0,-12,-10,2]*(A)+
    evalAt x [0,-12,-10,2]*(A^2)+
    evalAt x [0,-10,-11]*(s^2*A)+
    evalAt x [-4,2,6]*(C*h)+
    evalAt x [4,16,21,9]*(C*s*b)

def vYx (x s : K) :=
    evalAt x [0,-8,-8]*(s)

def vYC (x b : K) :=
    evalAt x [0,-12,-12]*(b)

def vYs (x A : K) :=
    evalAt x [0,4,4]*(1)+
    evalAt x [0,4,4]*(A)

def vYA (x C s A b : K) :=
    evalAt x [4,10]*(s*A)+
    evalAt x [-4,-2,2]*(C*b)

def vYb (x s b h : K) :=
    evalAt x [-4]*(h)+
    evalAt x [4,24]*(s*b)

def vYh (x C s A b h : K) :=
    evalAt x [0,16,22,6]*(b)+
    evalAt x [0,12,24,12]*(A*b)+
    evalAt x [0,2]*(s*h)+
    evalAt x [0,10,10]*(s^2*b)+
    evalAt x [-4,0,-1]*(C*s*A)+
    evalAt x [4,4,1,1]*(C^2*b)

def vTx (x C s b : K) :=
    evalAt x [0,16,48,48,16]*(b)+
    evalAt x [0,16,32,16]*(C*s)

def vTC (x C s A b : K) :=
    evalAt x [-8,-16,-8]*(s)+
    evalAt x [0,12,12]*(s*A)+
    evalAt x [0,12,24,12]*(C*b)+
    evalAt x [8,16,8]*(C^2*s)

def vTs (x C s A h : K) :=
    evalAt x [8,16,8]*(h)+
    evalAt x [8,16,8]*(C)+
    evalAt x [8,16,8]*(C*A)+
    evalAt x [8,16,8]*(C*s^2)

def vTA (x C s A b h : K) :=
    evalAt x [-8,-20,-16,-4]*(b)+
    evalAt x [-16,-24,0,8]*(A*b)+
    evalAt x [4,4]*(s*h)+
    evalAt x [-4,-8,-4]*(s^2*b)+
    evalAt x [20,18,-2]*(C*s*A)+
    evalAt x [4,10,8,2]*(C^2*b)

def vTb (x C s A b h : K) :=
    evalAt x [-8,-12,0,4]*(b^2)+
    evalAt x [8,12,4]*(A)+
    evalAt x [8,12,4]*(A^2)+
    evalAt x [4,-10]*(s^2*A)+
    evalAt x [4,4]*(C*h)+
    evalAt x [16,6,-10]*(C*s*b)

def vTh (x C s A b h : K) :=
    evalAt x [0,92,184,92]*(b*h)+
    evalAt x [0,124,154,-64,-94]*(s*b^2)+
    evalAt x [8,16,30,22]*(s*A)+
    evalAt x [0,-16,-4,12]*(s*A^2)+
    evalAt x [0,-22,-15]*(s^3*A)+
    evalAt x [8,20,14,0,-2]*(C*b)+
    evalAt x [16,40,22,-12,-10]*(C*A*b)+
    evalAt x [28,56,28]*(C*s*h)+
    evalAt x [4,10,1,-5]*(C*s^2*b)+
    evalAt x [4,4,1,1]*(C^2*s*A)+
    evalAt x [-4,-8,-5,-2,-1]*(C^3*b)

structure System (x C s A b h : K) (X Y T : K → K) : Prop where
  dlX : Law X
  dlY : Law Y
  dlT : Law T
  dXx : X x=vXx x C
  dXC : X C=vXC x C A
  dXs : X s=vXs x C s b
  dXA : X A=vXA x s b h
  dYx : Y x=vYx x s
  dYC : Y C=vYC x b
  dYs : Y s=vYs x A
  dYb : Y b=vYb x s b h
  dTx : T x=vTx x C s b
  dTs : T s=vTs x C s A h
  sideY : 2*(x+1)*Y A=T C+8*(x+1)^2*((A+1)*s-C*(C*s+(x+1)*b))
  sideX : 2*(x+1)*X b=T C+8*(x+1)*(C*(x-1)*(C*s+(x+1)*b)+(A+1)*s)-
    2*(X C*s+C*X s+X x*b)
  eqXYC : bracket X Y C=8*s*x*X C+12*C*x*(x+1)*Y C+4*x*T C
  eqTXC : bracket T X C=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*X C +
    8*(A+1)*(x+1)^2*Y C -16*C*x*(x+1)*T C
  eqTYC : bracket T Y C=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*Y C -
    8*(A+1)*(x+1)^2*X C +16*s*x*T C
  eqTXs : bracket T X s=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*X s +
    8*(A+1)*(x+1)^2*Y s -16*C*x*(x+1)*T s
  eqTYs : bracket T Y s=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*Y s -
    8*(A+1)*(x+1)^2*X s +16*s*x*T s
  eqTYb : bracket T Y b=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*Y b -
    8*(A+1)*(x+1)^2*X b +16*s*x*T b
  eqTXA : bracket T X A=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*X A +
    8*(A+1)*(x+1)^2*Y A -16*C*x*(x+1)*T A
  eqTYA : bracket T Y A=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*Y A -
    8*(A+1)*(x+1)^2*X A +16*s*x*T A
  eqTXh : bracket T X h=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*X h +
    8*(A+1)*(x+1)^2*Y h -16*C*x*(x+1)*T h
  eqTYh : bracket T Y h=8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*Y h -
    8*(A+1)*(x+1)^2*X h +16*s*x*T h

end
end Three.FrameJet
