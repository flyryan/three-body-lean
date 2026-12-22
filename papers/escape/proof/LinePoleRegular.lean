import LinePoleEquation

/-! All coefficients of the monic velocity-ratio equation are regular on a simple binary divisor. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


variable (a : Crossing S u D Z) (v : Simple S u H) (p : Recurrence D Z H N c)
include a v p

theorem regular (i : ℕ) (l : i ≤ N) : c i ∈ S := by
  induction i with
  | zero => rw [p.initial];exact S.one_mem
  | succ i ih =>
    have k := ih (Nat.le_of_succ_le l)
    let b := ((i:E)+1)*(ratio D H + ratio D u)
    have bS : b ∈ S :=
      S.mul_mem (S.add_mem (nat_mem S i) S.one_mem) (v.sum a.toLocal a.dx a.sx)
    apply a.toLocal.down a.dx a.sx a.du i bS
    have t := a.toLocal.log a.dy a.sy
    have y := S.sub_mem
      (S.mul_mem (S.sub_mem (t (c N)) (S.mul_mem (nat_mem S (N-i)) (t H))) k)
      (S.mul_mem a.reg (a.sy _ k))
    have z : u * ratio D u = 1 := by rw [ratio,mul_div_cancel₀ _ a.ne,a.du]
    dsimp only [b]
    convert y using 1
    linear_combination u*(p.eq i (Nat.le_of_succ_le l)) + ((i:E)+1)*c (i+1)*z

end
end Three.LinePole
