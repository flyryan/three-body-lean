import ContactRowsThird

/-! Monomial identities for rows 41 to 48. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row41 : ContactCode.read x a41 (mon C s A b h) 82=
    C*fXXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a41,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXR]
  ring

omit [CharZero K] in
lemma row42 : ContactCode.read x a42 (mon C s A b h) 82=
    C*fYYR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a42,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYR]
  ring

omit [CharZero K] in
lemma row43 : ContactCode.read x a43 (mon C s A b h) 82=
    C*fYXS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a43,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYXS]
  ring

omit [CharZero K] in
lemma row44 : ContactCode.read x a44 (mon C s A b h) 82=
    C*fXYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a44,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXYS]
  ring

omit [CharZero K] in
lemma row45 : ContactCode.read x a45 (mon C s A b h) 82=
    C*fXXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a45,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXXP]
  ring

omit [CharZero K] in
lemma row46 : ContactCode.read x a46 (mon C s A b h) 82=
    s^3*fS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a46,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fS]
  ring

omit [CharZero K] in
lemma row47 : ContactCode.read x a47 (mon C s A b h) 82=
    s^4*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a47,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row48 : ContactCode.read x a48 (mon C s A b h) 82=
    s^3*fYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a48,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYP]
  ring


end
end Three.ContactRows
