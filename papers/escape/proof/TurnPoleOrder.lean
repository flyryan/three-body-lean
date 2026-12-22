import MirrorUnionFinal

/-! Regular coefficients at a pole of arbitrary strictly positive order. -/
namespace Three.TurnPole
noncomputable section
open LogPole LinePole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y H : E}
  {D Y Z : E → E} {N i k : ℕ} {c : ℕ → E}


structure Pole (S : Subring E) (u H : E) (k : ℕ) : Prop where
  pos : 0 < k
  ne : H ≠ 0
  value : u^k*H ∈ S
  inv : (u^k*H)⁻¹ ∈ S

omit [CharZero E] in
lemma one_pole (v : Simple S u H) : Pole S u H 1 :=
  ⟨Nat.zero_lt_one,v.ne,by simpa using v.value,by simpa using v.inv⟩

omit [CharZero E] in
lemma Pole.sum (v : Pole S u H k) (a : Local S u) (d : Law D) (s : Stable S D) :
    ratio D H + (k:E)*ratio D u ∈ S := by
  rw [add_comm,←power d a.ne,←product d (pow_ne_zero _ a.ne) v.ne,ratio,div_eq_mul_inv]
  exact S.mul_mem (s _ v.value) v.inv

variable (a : Crossing S u D Y) (v : Pole S u H k) (p : Recurrence D Y H N c)
include a v p

theorem regular (i : ℕ) (l : i ≤ N) : c i ∈ S := by
  induction i with
  | zero => rw [p.initial];exact S.one_mem
  | succ i ih =>
    have w := ih (Nat.le_of_succ_le l)
    let b := ((i:E)+1)*(ratio D H + (k:E)*ratio D u)
    have bS : b ∈ S :=
      S.mul_mem (S.add_mem (nat_mem S i) S.one_mem) (v.sum a.toLocal a.dx a.sx)
    apply a.toLocal.down a.dx a.sx a.du ((i+1)*k-1) bS
    have t := a.toLocal.log a.dy a.sy
    have y := S.sub_mem
      (S.mul_mem (S.sub_mem (t (c N)) (S.mul_mem (nat_mem S (N-i)) (t H))) w)
      (S.mul_mem a.reg (a.sy _ w))
    have z : u * ratio D u = 1 := by rw [ratio,mul_div_cancel₀ _ a.ne,a.du]
    have m : 1 ≤ (i+1)*k := Nat.mul_pos (Nat.succ_pos i) v.pos
    dsimp only [b]
    rw [Nat.cast_sub m,Nat.cast_mul,Nat.cast_succ,Nat.cast_one]
    convert y using 1
    linear_combination u*(p.eq i (Nat.le_of_succ_le l)) + ((i:E)+1)*k*c (i+1)*z

end
end Three.TurnPole
