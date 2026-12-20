import FrameScaleInputs

/-! The scaled commutator identities. -/
namespace Three.FrameScale
noncomputable section
open Three.FrameJet _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x C s c z r A b h w : K} {X Y T D : K → K} {L : Subfield K}


omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma four (d : Law D) : D 4=0 := by
  simpa using ContactFlow.const d 4

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma eight (d : Law D) : D 8=0 := by
  simpa using ContactFlow.const d 8

variable (u : Normal L x C s A b h X Y T)
include u

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma across (v : w∈L) :
    bracket (hor x X) (hor x Y) w=8*s*x*hor x X w+
      12*C*x*(x+1)*hor x Y w+4*x*spin x T w := by
  have e := u.xy w v
  unfold bracket at e
  simp only [bracket,hor,spin,prodD u.dX,prodD u.dY,four u.dX,four u.dY,
    u.dX.add,u.dY.add,u.dX.one,u.dY.one,u.xx,u.yx]
  linear_combination 16*(x+1)^2*e

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma left (v : w∈L) :
    bracket (spin x T) (hor x X) w=
      8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*hor x X w+
      8*(A+1)*(x+1)^2*hor x Y w-16*C*x*(x+1)*spin x T w := by
  have e := u.txc w v
  unfold bracket at e
  simp only [bracket,hor,spin,prodD u.dX,prodD u.dT,ContactFlow.pow u.dX,
    eight u.dX,four u.dT,u.dX.add,u.dT.add,u.dX.one,u.dT.one,u.xx,u.tx]
  linear_combination 32*(x+1)^3*e

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma right (v : w∈L) :
    bracket (spin x T) (hor x Y) w=
      8*(x+1)*(3*x+1)*(C*s+(x+1)*b)*hor x Y w-
      8*(A+1)*(x+1)^2*hor x X w+16*s*x*spin x T w := by
  have e := u.tyc w v
  unfold bracket at e
  simp only [bracket,hor,spin,prodD u.dY,prodD u.dT,ContactFlow.pow u.dY,
    eight u.dY,four u.dT,u.dY.add,u.dT.add,u.dY.one,u.dT.one,u.yx,u.tx]
  linear_combination 32*(x+1)^3*e

end
end Three.FrameScale
