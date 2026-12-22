import FrameJetRight

/-! The two alternatives from the frame commutators. -/
namespace Three.FrameJet
noncomputable section
open Three.ContactRows _root_.Three.ContactCode
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x C s A b h : K}
  {X Y T : K → K}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

variable (u : System x C s A b h X Y T) (p : 0<x)
include u p

theorem rulesX : ContactFlow.RulesX x C s A b h X := by
  exact ⟨u.dlX,u.dXx,u.dXC,u.dXs,u.dXA,dXb u p,dXh u p⟩

theorem rulesY : ContactFlow.RulesY x C s A b h Y := by
  exact ⟨u.dlY,u.dYx,u.dYC,u.dYs,dYA u p,u.dYb,dYh u p⟩

theorem rigid (n : s≠0) : A=0 ∧ b=0 ∧ h=0 :=
  ContactFlow.rigid (rulesX u p) (rulesY u p) (conditionP u p) (conditionQ u p)
    (conditionR u p) (conditionS u p) p n

theorem exceptional (n : s=0) : A= -1 ∧ b=0 ∧ h=0 := by
  have v := u.dYs
  have w := u.dXs
  have r := u.dTs
  rw [n,u.dlY.zero] at v
  rw [n,u.dlX.zero] at w
  rw [n,u.dlT.zero] at r
  simp only [vYs,evalAt] at v
  simp only [vXs,evalAt] at w
  simp only [vTs,evalAt] at r
  have a : A= -1 := by
    apply mul_left_cancel₀ (show 4*x*(x+1)≠0 by positivity)
    linear_combination -v
  refine ⟨a,?_,?_⟩
  · apply mul_left_cancel₀ (show 4*x*(x+1)^2≠0 by positivity)
    linear_combination -w
  · rw [a] at r
    apply mul_left_cancel₀ (show 8*(x+1)^2≠0 by positivity)
    linear_combination -r

theorem alternatives : b=0 ∧ h=0 ∧ (A=0 ∨ (s=0 ∧ A= -1)) := by
  by_cases n : s=0
  · obtain ⟨a,y,z⟩ := exceptional u p n
    exact ⟨y,z,Or.inr ⟨n,a⟩⟩
  obtain ⟨a,y,z⟩ := rigid u p n
  exact ⟨y,z,Or.inl a⟩

end
end Three.FrameJet
