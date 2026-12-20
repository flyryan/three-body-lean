import ContactRowsSecond

/-! Monomial identities for rows 31 to 40. -/
namespace Three.ContactRows
noncomputable section
open _root_.Three.ContactCode _root_.Three.ContactCode.Frame
variable {K : Type} [Field K] [CharZero K] {x C s A b h : K} {D : K → K}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

omit [CharZero K] in
lemma row31 : ContactCode.read x a31 (mon C s A b h) 82=
    C*s*A*fQ x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a31,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fQ]
  ring

omit [CharZero K] in
lemma row32 : ContactCode.read x a32 (mon C s A b h) 82=
    C*s*b*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a32,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring

omit [CharZero K] in
lemma row33 : ContactCode.read x a33 (mon C s A b h) 82=
    C*s*fYR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a33,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYR]
  ring

omit [CharZero K] in
lemma row34 : ContactCode.read x a34 (mon C s A b h) 82=
    C*s*fXS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a34,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXS]
  ring

omit [CharZero K] in
lemma row35 : ContactCode.read x a35 (mon C s A b h) 82=
    C*s*fYXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a35,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYXP]
  ring

omit [CharZero K] in
lemma row36 : ContactCode.read x a36 (mon C s A b h) 82=
    C*A*fR x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a36,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fR]
  ring

omit [CharZero K] in
lemma row37 : ContactCode.read x a37 (mon C s A b h) 82=
    C*A*fXP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a37,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fXP]
  ring

omit [CharZero K] in
lemma row38 : ContactCode.read x a38 (mon C s A b h) 82=
    C*b*fS x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a38,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fS]
  ring

omit [CharZero K] in
lemma row39 : ContactCode.read x a39 (mon C s A b h) 82=
    C*b*fYP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a39,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fYP]
  ring

omit [CharZero K] in
lemma row40 : ContactCode.read x a40 (mon C s A b h) 82=
    C*h*fP x C s A b h := by
  simp only [ContactCode.read,ContactCode.dot,a40,mon,show evalAt x []=0 from rfl,zero_mul,
    add_zero,zero_add,fP]
  ring


end
end Three.ContactRows
