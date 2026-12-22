import ContactFlowSecond

/-! Differentiating the scalar equations. XXP, XXR, XXS. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextXXP (d : RulesX x C s A b h D) (e : fXP x C s A b h=0) :
    fXXP x C s A b h=0 := by
  have j := congrArg D e
  unfold fXP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXXP
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextXXR (d : RulesX x C s A b h D) (e : fXR x C s A b h=0) :
    fXXR x C s A b h=0 := by
  have j := congrArg D e
  unfold fXR at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXXR
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextXXS (d : RulesX x C s A b h D) (e : fXS x C s A b h=0) :
    fXXS x C s A b h=0 := by
  have j := congrArg D e
  unfold fXS at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXXS
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
