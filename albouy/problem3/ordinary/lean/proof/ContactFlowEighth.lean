import ContactFlowSeventh

/-! Differentiating the scalar equations. YXXP. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextYXXP (d : RulesY x C s A b h D) (e : fXXP x C s A b h=0) :
    fYXXP x C s A b h=0 := by
  have j := congrArg D e
  unfold fXXP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYXXP
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
