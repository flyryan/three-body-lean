import FrameJetThird

/-! The remaining derivative. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

lemma dTh : T h=vTh x C s A b h := by
  have w := u.eqTYb
  rw [bracket,dTb u p,u.dYb] at w
  simp only [vTb,vYb,evalAt,
    u.dlT.add,prodD u.dlT,u.dlT.zero,ContactFlow.const u.dlT,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,ContactFlow.pow u.dlY] at w
  simp only [dTb u p,u.dTs,u.dTx,dXb u p,dYA u p,u.dYC,u.dYb,dYh u p,u.dYs,u.dYx] at w
  apply mul_left_cancel₀ (show 4≠(0:K) by positivity)
  simp only [vTb,vTs,vTx,vXb,vYA,vYC,vYb,vYh,vYs,vYx,evalAt] at w
  simp only [vTh,evalAt]
  linear_combination -w

end
end Three.FrameJet
