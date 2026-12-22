import FrameJetData

/-! Three missing derivatives from the first commutator. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

lemma dTC : T C=vTC x C s A b := by
  have w := u.eqXYC
  rw [bracket,u.dXC,u.dYC] at w
  simp only [vXC,vYC,evalAt,
    u.dlX.add,prodD u.dlX,u.dlX.zero,ContactFlow.const u.dlX,
    u.dlY.add,prodD u.dlY,u.dlY.zero,ContactFlow.const u.dlY,u.dlY.one,ContactFlow.pow u.dlY] at w
  simp only [u.dXx,u.dYC,u.dYx] at w
  have v := u.sideX
  rw [u.dXC,u.dXs,u.dXx] at v
  apply mul_left_cancel₀ (show (16:K)*x≠0 by positivity)
  simp only [vXC,vXs,vXx,evalAt] at v
  simp only [vXx,vYC,vYx,evalAt] at w
  simp only [vTC,evalAt]
  linear_combination -w - 6*x*v - 6*x*u.sideY

lemma dYA : Y A=vYA x C s A b := by
  apply mul_left_cancel₀ (show 2*(x+1)≠0 by positivity)
  have v := u.sideY
  rw [dTC u p] at v
  simp only [vYA,vTC,evalAt] at v ⊢
  linear_combination v

lemma dXb : X b=vXb x C s A b := by
  apply mul_left_cancel₀ (show 2*(x+1)≠0 by positivity)
  have v := u.sideX
  rw [dTC u p,u.dXC,u.dXs,u.dXx] at v
  simp only [vXb,vTC,vXC,vXs,vXx,evalAt] at v ⊢
  linear_combination v

end
end Three.FrameJet
