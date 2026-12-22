import LinePoleRegular

/-! No coefficient can vanish on the divisor. The positive integer factors have no resonance. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


variable (a : Crossing S u D Z) (v : Simple S u H) (p : Recurrence D Z H N c)

include a v p
omit [CharZero E] in
lemma leading (m : ℕ) (l : i < N) (z : ratio Z (c N) - (m:E)*ratio Z u ∈ S)
    (t : c (i+1) ∈ S) (k : c i ∈ S) :
    Multiple S u (((i:E)+1)*c (i+1) + (↑(m+(N-i)):E)* Z u * c i) := by
  have x : u * ratio D u = 1 := by rw [ratio,mul_div_cancel₀ _ a.ne,a.du]
  have j : u * ratio Z u = Z u := by rw [ratio,mul_div_cancel₀ _ a.ne]
  refine ⟨_,S.add_mem
    (S.sub_mem (S.add_mem (a.sx _ t) (S.mul_mem
      (S.mul_mem (S.add_mem (nat_mem S i) S.one_mem) (v.sum a.toLocal a.dx a.sx)) t))
      (S.mul_mem (S.sub_mem z (S.mul_mem (nat_mem S (N-i))
        (v.sum a.toLocal a.dy a.sy))) k)) (a.sy _ k),?_⟩
  rw [Nat.cast_add]
  linear_combination -u*(p.eq i l.le) - ((i:E)+1)*c (i+1)*x -
    ((m:E)+↑(N-i))*c i*j

theorem units (i : ℕ) (l : i ≤ N) : c i ≠ 0 ∧ (c i)⁻¹ ∈ S := by
  obtain ⟨m,z⟩ := a.toLocal.regular_log a.dy a.sy (regular a v p N le_rfl) p.last
  induction i with
  | zero => simp [p.initial]
  | succ i ih =>
    have b : i < N := l
    have y := regular a v p _ l
    have g := regular a v p _ b.le
    obtain ⟨r,w⟩ := ih b.le
    have e : ¬Multiple S u (c (i+1)) := by
      rintro ⟨q,h,d⟩
      obtain ⟨t,k,j⟩ := leading a v p m b z y g
      have f : m+(N-i) ≠ 0 := by omega
      apply a.toLocal.impossible (x:=(↑(m+(N-i)):E) * Z u * c i)
      · refine ⟨_,S.sub_mem k (S.mul_mem (S.add_mem (nat_mem S i) S.one_mem) h),?_⟩
        linear_combination j - ((i:E)+1)*d
      · rw [mul_inv,mul_inv]
        exact S.mul_mem (S.mul_mem (a.toLocal.inverse_int _ f) a.transverse) w
      · exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr f) a.zu) r
    exact ⟨fun l => e ⟨0,S.zero_mem,by rw [l,mul_zero]⟩,(a.decide y).resolve_right e⟩

end
end Three.LinePole
