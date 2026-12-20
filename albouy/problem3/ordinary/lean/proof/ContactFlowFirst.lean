import ContactFlowRules

/-! Differentiating the scalar equations. XP, XR, XS. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextXP (d : RulesX x C s A b h D) (e : fP x C s A b h=0) :
    fXP x C s A b h=0 := by
  have j := congrArg D e
  unfold fP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXP
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextXR (d : RulesX x C s A b h D) (e : fR x C s A b h=0) :
    fXR x C s A b h=0 := by
  have j := congrArg D e
  unfold fR at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXR
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextXS (d : RulesX x C s A b h D) (e : fS x C s A b h=0) :
    fXS x C s A b h=0 := by
  have j := congrArg D e
  unfold fS at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fXS
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
