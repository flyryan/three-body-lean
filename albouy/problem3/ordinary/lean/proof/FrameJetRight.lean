import FrameJetLeft

/-! Second compatibility on h. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

theorem conditionS : fS x C s A b h=0 := by
  have w := u.eqTYh
  rw [bracket,dTh u p,dYh u p] at w
  simp only [vTh,vYh,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,ContactFlow.pow u.dlT,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at w
  simp only [dTA u p,dTC u p,dTb u p,dTh u p,u.dTs,u.dTx,dXh u p,dYA u p,u.dYC,u.dYb,dYh u p,u.dYs,u.dYx] at w
  have r := u.eqTYA
  rw [bracket,dTA u p,dYA u p] at r
  simp only [vTA,vYA,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at r
  simp only [dTA u p,dTC u p,dTb u p,u.dTs,u.dTx,u.dXA,dYA u p,u.dYC,u.dYb,dYh u p,u.dYs,u.dYx] at r
  simp only [vTA,vTC,vTb,vTs,vTx,vXA,vYA,vYC,vYb,vYh,vYs,vYx,evalAt] at r
  apply mul_left_cancel₀ (show 4*x≠(0:K) by positivity)
  simp only [vTA,vTC,vTb,vTh,vTs,vTx,vXh,vYA,vYC,vYb,vYh,vYs,vYx,evalAt] at w
  simp only [fS,evalAt]
  linear_combination w + C*r

end
end Three.FrameJet
