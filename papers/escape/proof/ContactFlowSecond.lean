import ContactFlowFirst

/-! Differentiating the scalar equations. YP, YR, YS. -/
namespace Three.ContactFlow
noncomputable section
open Three.ContactRows _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma nextYP (d : RulesY x C s A b h D) (e : fP x C s A b h=0) :
    fYP x C s A b h=0 := by
  have j := congrArg D e
  unfold fP at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYP
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextYR (d : RulesY x C s A b h D) (e : fR x C s A b h=0) :
    fYR x C s A b h=0 := by
  have j := congrArg D e
  unfold fR at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYR
  simp only [evalAt]
  linear_combination j

omit [CharZero K] in
lemma nextYS (d : RulesY x C s A b h D) (e : fS x C s A b h=0) :
    fYS x C s A b h=0 := by
  have j := congrArg D e
  unfold fS at j
  simp only [evalAt,d.law.add,d.law.zero,prodD d.law,const d.law,pow d.law,
    d.dx,d.dC,d.ds,d.dA,d.db,d.dh] at j
  unfold fYS
  simp only [evalAt]
  linear_combination j


end
end Three.ContactFlow
