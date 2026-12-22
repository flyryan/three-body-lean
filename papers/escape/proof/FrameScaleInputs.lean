import FrameJetFinal

/-! Unscaled scalar equations and commutator action on the basic subfield. -/
namespace Three.FrameScale
noncomputable section
open Three.FrameJet _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x C s c z r A b h w : K} {X Y T D : K → K} {L : Subfield K}


structure Chart (L : Subfield K) (x C s c z r : K) (X Y T : K → K) : Prop where
  dX : Law X
  dY : Law Y
  dT : Law T
  xx : X x=2*C*x*(x+1)
  yx : Y x= -2*s*x
  tx : T x=2*z*x
  xs : X s=x*z
  ys : Y s=x*c
  ts : T s=r
  xC : X C=x*(C^2+3*c-4)
  yC : (x+1)*Y C=3*x*(C*s-z)
  xc : X c=r-C*c-s*z
  yc : Y c=T C-C*z+c*s
  xz : X z=C*(x-1)*z+(x+1)*T C+c*s
  yz : Y z=C*c*(x+1)-r+s*z
  basicX : x∈L
  basicC : C∈L
  basicS : s∈L
  basicU : c∈L
  basicZ : z∈L
  basicR : r∈L
  xy : ∀ w∈L, bracket X Y w=2*x*T w+C*x*Y w
  txc : ∀ w∈L, bracket T X w=z*X w+c*Y w
  tyc : ∀ w∈L, bracket T Y w=z*Y w-c*X w

def hor (x : K) (D : K → K) (w : K) := 4*(x+1)*D w
def spin (x : K) (T : K → K) (w : K) := 8*(x+1)^2*T w

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma hor_law (d : Law D) (x : K) : Law (hor x D) := d.scale _

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma spin_law (d : Law T) (x : K) : Law (spin x T) := d.scale _

abbrev Normal (L : Subfield K) (x C s A b h : K) (X Y T : K → K) :=
  Chart L x C s (A+1) (C*s+(x+1)*b) (C*(1+A+s^2)+h) X Y T

end
end Three.FrameScale
