import FrameScaleBracket

/-! The first derivative data after rescaling. -/
namespace Three.FrameScale
noncomputable section
open Three.FrameJet _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {x C s c z r A b h w : K} {X Y T D : K → K} {L : Subfield K}

variable (u : Normal L x C s A b h X Y T)
include u

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma massX : hor x X x=vXx x C := by
  simp only [hor,u.xx,vXx,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma slopeX : hor x X C=vXC x C A := by
  simp only [hor,u.xC,vXC,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma heightX : hor x X s=vXs x C s b := by
  simp only [hor,u.xs,vXs,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma firstX : hor x X A=vXA x s b h := by
  have w := u.xc
  rw [u.dX.add,u.dX.one] at w
  simp only [hor,vXA,evalAt]
  linear_combination 4*(x+1)*w

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma massY : hor x Y x=vYx x s := by
  simp only [hor,u.yx,vYx,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma slopeY : hor x Y C=vYC x b := by
  simp only [hor,vYC,evalAt]
  linear_combination 4*u.yC

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma heightY : hor x Y s=vYs x A := by
  simp only [hor,u.ys,vYs,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma massT : spin x T x=vTx x C s b := by
  simp only [spin,u.tx,vTx,evalAt]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma heightT : spin x T s=vTs x C s A h := by
  simp only [spin,u.ts,vTs,evalAt]
  ring

end
end Three.FrameScale
