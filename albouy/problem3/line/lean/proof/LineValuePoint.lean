import LineBalanceFinal

/-! An elementary value calculus in a local subring of a field. -/
namespace Three.LineValue
noncomputable section
open ZPlane LogPole LinePole LineBalance
variable {K E : Type*} [Field K] [Field E] {x y z : E} {a b c : K}


structure Point (K E : Type*) [Field K] [Field E] where
  S : Subring E
  u : E
  i : K →+* E
  loc : Local S u
  constant : ∀ a, i a ∈ S

def Value (P : Point K E) (x : E) (a : K) := Multiple P.S P.u (x-P.i a)
variable {P : Point K E}

theorem small_zero (P : Point K E) : Multiple P.S P.u 0 := ⟨0,P.S.zero_mem,(mul_zero _).symm⟩

theorem Value.small : Value P x 0 ↔ Multiple P.S P.u x := by
  rw [Value,map_zero,sub_zero]

theorem Point.const (P : Point K E) (a : K) : Value P (P.i a) a := by
  rw [Value,sub_self]
  exact small_zero P

theorem Point.zero (P : Point K E) : Value P 0 0 := Value.small.mpr (small_zero P)

theorem Point.one (P : Point K E) : Value P 1 1 := by simpa using P.const 1

theorem Value.reg (h : Value P x a) : x ∈ P.S := by
  obtain ⟨t,k,g⟩ := h
  rw [sub_eq_iff_eq_add.mp g]
  exact P.S.add_mem (P.S.mul_mem P.loc.reg k) (P.constant _)

theorem Value.sub (h : Value P x a) (k : Value P y b) : Value P (x-y) (a-b) := by
  unfold Value at *
  rw [map_sub]
  convert h.minus k using 1
  ring

theorem Value.neg (h : Value P x a) : Value P (-x) (-a) := by
  simpa only [zero_sub] using P.zero.sub h

theorem Value.add (h : Value P x a) (k : Value P y b) : Value P (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

theorem Value.mul (h : Value P x a) (k : Value P y b) : Value P (x*y) (a*b) := by
  have j := k.reg
  unfold Value at *
  rw [map_mul]
  obtain ⟨s,m,f⟩ := h
  obtain ⟨r,n,g⟩ := k
  refine ⟨_,P.S.add_mem (P.S.mul_mem m j) (P.S.mul_mem (P.constant a) n),?_⟩
  linear_combination y*f + P.i a*g

end
end Three.LineValue
