import FrameJetSecond

/-! The two horizontal derivatives of the last scalar. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

lemma dXh : X h=vXh x C s A b h := by
  have w := u.eqTXs
  rw [bracket,u.dTs,u.dXs] at w
  simp only [vTs,vXs,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,ContactFlow.pow u.dlX] at w
  simp only [dTC u p,dTb u p,u.dTs,u.dTx,u.dXA,u.dXC,u.dXs,u.dXx,u.dYs] at w
  apply mul_left_cancel₀ (show 8*(x+1)^2≠(0:K) by positivity)
  simp only [vTC,vTb,vTs,vTx,vXA,vXC,vXs,vXx,vYs,evalAt] at w
  simp only [vXh,evalAt]
  linear_combination -w

lemma dYh : Y h=vYh x C s A b h := by
  have w := u.eqTYs
  rw [bracket,u.dTs,u.dYs] at w
  simp only [vTs,vYs,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,u.dlT.one,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at w
  simp only [dTA u p,u.dTx,u.dXs,dYA u p,u.dYC,u.dYs,u.dYx] at w
  apply mul_left_cancel₀ (show 8*(x+1)^2≠(0:K) by positivity)
  simp only [vTA,vTx,vXs,vYA,vYC,vYs,vYx,evalAt] at w
  simp only [vYh,evalAt]
  linear_combination -w

end
end Three.FrameJet
