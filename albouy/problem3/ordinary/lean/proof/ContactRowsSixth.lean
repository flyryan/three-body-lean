import ContactRowsFifth

/-! Monomial identities for rows 60 to 65. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row60 : ContactCode.read x a60 (mon C s A b h) 82=
    s*fYXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a60,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYXR]
  ring

omit [CharZero K] in
lemma row61 : ContactCode.read x a61 (mon C s A b h) 82=
    s*fXYR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a61,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXYR]
  ring

omit [CharZero K] in
lemma row62 : ContactCode.read x a62 (mon C s A b h) 82=
    s*fXXS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a62,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXS]
  ring

omit [CharZero K] in
lemma row63 : ContactCode.read x a63 (mon C s A b h) 82=
    s*fYYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a63,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYS]
  ring

omit [CharZero K] in
lemma row64 : ContactCode.read x a64 (mon C s A b h) 82=
    s*fYXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a64,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYXXP]
  ring

omit [CharZero K] in
lemma row65 : ContactCode.read x a65 (mon C s A b h) 82=
    A^2*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a65,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring


end
end Three.ContactRows
