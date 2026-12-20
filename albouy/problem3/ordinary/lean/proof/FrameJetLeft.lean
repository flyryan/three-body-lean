import FrameJetPair

/-! First compatibility on h. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

theorem conditionR : fR x C s A b h=0 := by
  have w := u.eqTXh
  rw [bracket,dTh u p,dXh u p] at w
  simp only [vTh,vXh,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,ContactFlow.pow u.dlT,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,ContactFlow.pow u.dlX] at w
  simp only [dTA u p,dTC u p,dTb u p,dTh u p,u.dTs,u.dTx,u.dXA,u.dXC,dXb u p,dXh u p,u.dXs,u.dXx,dYh u p] at w
  have r := u.eqTXA
  rw [bracket,dTA u p,u.dXA] at r
  simp only [vTA,vXA,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,ContactFlow.pow u.dlX] at r
  simp only [dTb u p,dTh u p,u.dTs,u.dTx,u.dXA,u.dXC,dXb u p,dXh u p,u.dXs,u.dXx,dYA u p] at r
  simp only [vTb,vTh,vTs,vTx,vXA,vXC,vXb,vXh,vXs,vXx,vYA,evalAt] at r
  apply mul_left_cancel₀ (show 4*x*(x+1)≠(0:K) by positivity)
  simp only [vTA,vTC,vTb,vTh,vTs,vTx,vXA,vXC,vXb,vXh,vXs,vXx,vYh,evalAt] at w
  simp only [fR,evalAt]
  linear_combination w + C*r

end
end Three.FrameJet
