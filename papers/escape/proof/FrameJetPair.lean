import FrameJetFourth

/-! Compatibility on A. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

theorem conditionP : fP x C s A b h=0 := by
  have w := u.eqTXA
  rw [bracket,dTA u p,u.dXA] at w
  simp only [vTA,vXA,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,ContactFlow.pow u.dlX] at w
  simp only [dTb u p,dTh u p,u.dTs,u.dTx,u.dXA,u.dXC,dXb u p,dXh u p,u.dXs,u.dXx,dYA u p] at w
  apply mul_left_cancel₀ (show 32*x*(x+1)≠(0:K) by positivity)
  simp only [vTb,vTh,vTs,vTx,vXA,vXC,vXb,vXh,vXs,vXx,vYA,evalAt] at w
  simp only [fP,evalAt]
  linear_combination w

theorem conditionQ : fQ x C s A b h=0 := by
  have w := u.eqTYA
  rw [bracket,dTA u p,dYA u p] at w
  simp only [vTA,vYA,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at w
  simp only [dTA u p,dTC u p,dTb u p,u.dTs,u.dTx,u.dXA,dYA u p,u.dYC,u.dYb,dYh u p,u.dYs,u.dYx] at w
  apply mul_left_cancel₀ (show 16*x*(x+1)≠(0:K) by positivity)
  simp only [vTA,vTC,vTb,vTs,vTx,vXA,vYA,vYC,vYb,vYh,vYs,vYx,evalAt] at w
  simp only [fQ,evalAt]
  linear_combination w

end
end Three.FrameJet
