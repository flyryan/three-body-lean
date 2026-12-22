import ContactRowsFourth

/-! Monomial identities for rows 49 to 59. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row49 : ContactCode.read x a49 (mon C s A b h) 82=
    s^2*A*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a49,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row50 : ContactCode.read x a50 (mon C s A b h) 82=
    s^2*b*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a50,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row51 : ContactCode.read x a51 (mon C s A b h) 82=
    s^2*fXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a51,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXR]
  ring

omit [CharZero K] in
lemma row52 : ContactCode.read x a52 (mon C s A b h) 82=
    s^2*fYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a52,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYS]
  ring

omit [CharZero K] in
lemma row53 : ContactCode.read x a53 (mon C s A b h) 82=
    s^2*fXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a53,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXP]
  ring

omit [CharZero K] in
lemma row54 : ContactCode.read x a54 (mon C s A b h) 82=
    s^2*fYYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a54,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYP]
  ring

omit [CharZero K] in
lemma row55 : ContactCode.read x a55 (mon C s A b h) 82=
    s*A*fS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a55,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fS]
  ring

omit [CharZero K] in
lemma row56 : ContactCode.read x a56 (mon C s A b h) 82=
    s*A*fYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a56,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYP]
  ring

omit [CharZero K] in
lemma row57 : ContactCode.read x a57 (mon C s A b h) 82=
    s*b*fR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a57,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fR]
  ring

omit [CharZero K] in
lemma row58 : ContactCode.read x a58 (mon C s A b h) 82=
    s*b*fXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a58,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXP]
  ring

omit [CharZero K] in
lemma row59 : ContactCode.read x a59 (mon C s A b h) 82=
    s*h*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a59,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring


end
end Three.ContactRows
