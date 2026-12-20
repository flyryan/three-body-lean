import LinePoleUnit

/-! The two leading equations, without divisions by velocity. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


def cofactor (Z : E → E) (H : E) (N : ℕ) (c : ℕ → E) := H * ratio Z (c N)

omit [CharZero E] in
lemma cancel (D : E → E) (h : H ≠ 0) : H * ratio D H = D H := mul_div_cancel₀ _ h

variable (d : Law D) (z : Law Z) (h : H ≠ 0) (p : Recurrence D Z H N c)
include d z h p
omit [CharZero E] in
theorem first :
    D (H*c 1) = cofactor Z H N c - (N:E)*Z H := by
  have t := p.eq 0 (Nat.zero_le _)
  rw [p.initial,z.one,mul_one,sub_zero,Nat.cast_zero,Nat.sub_zero] at t
  rw [prodD d,cofactor]
  linear_combination H*t - c 1*(cancel D h) - (N:E)*(cancel Z h)

omit [CharZero E] in
theorem second (q : 0 < N) :
    D (H^2*c 2) = (cofactor Z H N c - ((N:E)-2)*Z H)*(H*c 1) - H*Z (H*c 1) := by
  have t := p.eq 1 q
  rw [Nat.cast_sub q,Nat.cast_one] at t
  rw [prodD d,powerD d,prodD z,cofactor]
  linear_combination H^2*t - 2*H*c 2*(cancel D h) - ((N:E)-1)*H*c 1*(cancel Z h)

end
end Three.LinePole
