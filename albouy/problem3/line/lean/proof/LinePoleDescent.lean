import LinePoleLog

/-! A pole cannot survive a first-order differential equation with a strictly positive exponent. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


variable (a : Local S u) (d : Law D) (s : Stable S D) (e : D u = 1)
include a d s e

lemma Local.down (i : ℕ) (g : b ∈ S)
    (y : u * (D x + b*x) - ((i:E)+1)*x ∈ S) : x ∈ S := by
  obtain ⟨m,k⟩ := a.clear x
  induction m with
  | zero => rwa [pow_zero,one_mul] at k
  | succ m ih =>
    apply ih
    have q : ((↑(m+i+1):E)+1)*(u^m*x) ∈ S := by
      have j := S.sub_mem (S.add_mem (s _ k) (S.mul_mem g k)) (S.mul_mem (S.pow_mem a.reg m) y)
      rw [prodD d,powerD d,e,pow_succ] at j
      rw [Nat.cast_succ,Nat.cast_add]
      convert j using 1
      ring
    have nz : ((↑(m+i+1):E)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+i+1)
    have v := S.mul_mem (a.ints (m+i+1)) q
    rwa [inv_mul_cancel_left₀ nz] at v

end
end Three.LinePole
