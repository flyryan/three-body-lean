import ContactRowsSixth

/-! Monomial identities for rows 66 to 72. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row66 : ContactCode.read x a66 (mon C s A b h) 82=
    A*b*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a66,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row67 : ContactCode.read x a67 (mon C s A b h) 82=
    A*fXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a67,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXR]
  ring

omit [CharZero K] in
lemma row68 : ContactCode.read x a68 (mon C s A b h) 82=
    A*fYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a68,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYS]
  ring

omit [CharZero K] in
lemma row69 : ContactCode.read x a69 (mon C s A b h) 82=
    A*fXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a69,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXP]
  ring

omit [CharZero K] in
lemma row70 : ContactCode.read x a70 (mon C s A b h) 82=
    A*fYYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a70,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYP]
  ring

omit [CharZero K] in
lemma row71 : ContactCode.read x a71 (mon C s A b h) 82=
    b^2*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a71,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row72 : ContactCode.read x a72 (mon C s A b h) 82=
    b*fYR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a72,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYR]
  ring


end
end Three.ContactRows
