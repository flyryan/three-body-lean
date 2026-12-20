import ContactRowsFirst

/-! Monomial identities for rows 19 to 30. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row19 : ContactCode.read x a19 (mon C s A b h) 82=
    C^2*s*fS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a19,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fS]
  ring

omit [CharZero K] in
lemma row20 : ContactCode.read x a20 (mon C s A b h) 82=
    C^2*s^2*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a20,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row21 : ContactCode.read x a21 (mon C s A b h) 82=
    C^2*s*fYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a21,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYP]
  ring

omit [CharZero K] in
lemma row22 : ContactCode.read x a22 (mon C s A b h) 82=
    C^2*A*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a22,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row23 : ContactCode.read x a23 (mon C s A b h) 82=
    C^2*b*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a23,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row24 : ContactCode.read x a24 (mon C s A b h) 82=
    C^2*fXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a24,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXR]
  ring

omit [CharZero K] in
lemma row25 : ContactCode.read x a25 (mon C s A b h) 82=
    C^2*fYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a25,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYS]
  ring

omit [CharZero K] in
lemma row26 : ContactCode.read x a26 (mon C s A b h) 82=
    C^2*fXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a26,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXP]
  ring

omit [CharZero K] in
lemma row27 : ContactCode.read x a27 (mon C s A b h) 82=
    C^2*fYYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a27,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYP]
  ring

omit [CharZero K] in
lemma row28 : ContactCode.read x a28 (mon C s A b h) 82=
    C*s^2*fR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a28,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fR]
  ring

omit [CharZero K] in
lemma row29 : ContactCode.read x a29 (mon C s A b h) 82=
    C*s^3*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a29,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row30 : ContactCode.read x a30 (mon C s A b h) 82=
    C*s^2*fXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a30,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXP]
  ring


end
end Three.ContactRows
