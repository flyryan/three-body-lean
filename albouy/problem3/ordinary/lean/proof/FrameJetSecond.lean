import FrameJetFirst

/-! Derivatives of A and b along T. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

lemma dTA : T A=vTA x C s A b h := by
  have w := u.eqTXC
  rw [bracket,dTC u p,u.dXC] at w
  simp only [vTC,vXC,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,u.dlT.one,ContactFlow.pow u.dlT,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,ContactFlow.pow u.dlX] at w
  simp only [dTC u p,u.dTx,u.dXA,u.dXC,dXb u p,u.dXs,u.dXx,u.dYC] at w
  apply mul_left_cancel₀ (show 12*x*(x+1)≠(0:K) by positivity)
  simp only [vTC,vTx,vXA,vXC,vXb,vXs,vXx,vYC,evalAt] at w
  simp only [vTA,evalAt]
  linear_combination w

lemma dTb : T b=vTb x C s A b h := by
  have w := u.eqTYC
  rw [bracket,dTC u p,u.dYC] at w
  simp only [vTC,vYC,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at w
  simp only [u.dTx,u.dXC,dYA u p,u.dYC,u.dYb,u.dYs,u.dYx] at w
  apply mul_left_cancel₀ (show 12*x*(x+1)≠(0:K) by positivity)
  simp only [vTx,vXC,vYA,vYC,vYb,vYs,vYx,evalAt] at w
  simp only [vTb,evalAt]
  linear_combination -w

end
end Three.FrameJet
