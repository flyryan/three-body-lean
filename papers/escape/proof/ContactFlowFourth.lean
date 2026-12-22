import ContactFlowThird

/-! Differentiating the scalar equations. XYR, XYS, YXP. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextXYR (d : RulesX x C s A b h D) (e : fYR x C s A b h=0) :
    fXYR x C s A b h=0 := by
  have j := congrArg D e
  unfold fYR at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXYR
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextXYS (d : RulesX x C s A b h D) (e : fYS x C s A b h=0) :
    fXYS x C s A b h=0 := by
  have j := congrArg D e
  unfold fYS at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXYS
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextYXP (d : RulesY x C s A b h D) (e : fXP x C s A b h=0) :
    fYXP x C s A b h=0 := by
  have j := congrArg D e
  unfold fXP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYXP
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
