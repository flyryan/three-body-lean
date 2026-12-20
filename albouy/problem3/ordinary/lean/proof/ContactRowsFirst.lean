import ContactRowsStart

/-! Monomial identities for rows 6 to 18. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row6 : ContactCode.read x a6 (mon C s A b h) 82=
    s*fS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a6,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fS]
  ring

omit [CharZero K] in
lemma row7 : ContactCode.read x a7 (mon C s A b h) 82=
    s^2*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a7,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row8 : ContactCode.read x a8 (mon C s A b h) 82=
    s*fYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a8,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYP]
  ring

omit [CharZero K] in
lemma row9 : ContactCode.read x a9 (mon C s A b h) 82=
    A*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a9,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row10 : ContactCode.read x a10 (mon C s A b h) 82=
    b*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a10,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row11 : ContactCode.read x a11 (mon C s A b h) 82=
    1*fXR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a11,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXR]
  ring

omit [CharZero K] in
lemma row12 : ContactCode.read x a12 (mon C s A b h) 82=
    1*fYS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a12,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYS]
  ring

omit [CharZero K] in
lemma row13 : ContactCode.read x a13 (mon C s A b h) 82=
    1*fXXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a13,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXXP]
  ring

omit [CharZero K] in
lemma row14 : ContactCode.read x a14 (mon C s A b h) 82=
    1*fYYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a14,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYYP]
  ring

omit [CharZero K] in
lemma row15 : ContactCode.read x a15 (mon C s A b h) 82=
    C^3*fR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a15,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fR]
  ring

omit [CharZero K] in
lemma row16 : ContactCode.read x a16 (mon C s A b h) 82=
    C^4*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a16,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row17 : ContactCode.read x a17 (mon C s A b h) 82=
    C^3*s*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a17,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row18 : ContactCode.read x a18 (mon C s A b h) 82=
    C^3*fXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a18,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXP]
  ring


end
end Three.ContactRows
