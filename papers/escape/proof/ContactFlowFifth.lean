import ContactFlowFourth

/-! Differentiating the scalar equations. YXR, YXS, YYP. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextYXR (d : RulesY x C s A b h D) (e : fXR x C s A b h=0) :
    fYXR x C s A b h=0 := by
  have j := congrArg D e
  unfold fXR at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYXR
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextYXS (d : RulesY x C s A b h D) (e : fXS x C s A b h=0) :
    fYXS x C s A b h=0 := by
  have j := congrArg D e
  unfold fXS at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYXS
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextYYP (d : RulesY x C s A b h D) (e : fYP x C s A b h=0) :
    fYYP x C s A b h=0 := by
  have j := congrArg D e
  unfold fYP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYYP
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
