import ContactRowsValues

/-! Reading the first five rows. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row1 : ContactCode.read x a1 (mon C s A b h) 82=
    1*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a1,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row2 : ContactCode.read x a2 (mon C s A b h) 82=
    C*fR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a2,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fR]
  ring

omit [CharZero K] in
lemma row3 : ContactCode.read x a3 (mon C s A b h) 82=
    C^2*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a3,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row4 : ContactCode.read x a4 (mon C s A b h) 82=
    C*s*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a4,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row5 : ContactCode.read x a5 (mon C s A b h) 82=
    C*fXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a5,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXP]
  ring


end
end Three.ContactRows
