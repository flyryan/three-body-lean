import LineWallSilent

/-! Clear the highest power of the local parameter and discard lower polynomial coefficients. -/
namespace Three.LineWall
noncomputable section
open Filter Topology ZPlane LogPole LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E}
variable {H : E → E} {x y z W p q α μ L r : E} {a b c d e f : K} {k n : ℕ}

theorem At.order (l : At P H z) {b R : E} (h : Value P b a) (ha : a ≠ 0)
    (r : R ∈ P.S)
    (g : b*(H y-(k:E)*y-x) = z^(k+1)*R) :
    Silent P H (x/z^k) := by
  refine ⟨y/z^k, ?_⟩
  have t : b * (x/z^k-H (y/z^k)) = -(z*R) := by
    rw [l.fraction]
    field_simp [l.nz]
    linear_combination -g
  have w : Value P (-(z*R)) 0 := by
    apply Value.small.mpr
    obtain ⟨u,p,j⟩ := Value.small.mp l.vanish
    refine ⟨-(u*R),P.S.neg_mem (P.S.mul_mem p r),?_⟩
    rw [j];ring
  simpa only [zero_div] using h.reduce ha w t

theorem numeral (l : Law H) (m : ℕ) : H (m:E)=0 := by
  induction m with
  | zero => rw [Nat.cast_zero,l.zero]
  | succ i u => rw [Nat.cast_succ,l.add,l.one,u,add_zero]

theorem digit (l : Law H) (i : ℕ) [i.AtLeastTwo] :
    H (OfNat.ofNat i : E)=0 := by
  exact numeral l i

theorem At.low [CharZero K] (l : At P H z) (k i : ℕ) (h : i < k) (a : K) :
    Silent P H (P.i a * z^i / z^k) := by
  let b : K := a / ((i:K)-k)
  have t : ((i:E)-(k:E))*P.i b = P.i a := by
    have n : (i:K)-(k:K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
    simpa only [b,map_mul,map_sub,map_natCast] using
      congrArg P.i (show ((i:K)-(k:K))*b=a from mul_div_cancel₀ a n)
  have e : H (P.i b * z^i / z^k) = P.i a * z^i / z^k := by
    rw [l.fraction,prodD l.law,l.zpow,l.constant,←t]
    ring
  exact ⟨P.i b * z^i / z^k, by rw [e, sub_self];exact P.zero⟩

end
end Three.LineWall
