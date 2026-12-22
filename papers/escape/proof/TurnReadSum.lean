import TurnReadBasic

/-! Reduce scale polynomials at one angular place with explicit control of the leading term. -/
namespace Three.TurnRead
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {p : (FieldOf K)[X]} {b : FieldOf K} {x y A : E} {a r : K}


theorem sums (f : ℕ → E) (g : ℕ → FieldOf K) (s : Finset ℕ)
    (h : ∀ i ∈ s,Value P (f i) (g i)) :
    Value P (∑ i ∈ s,f i) (∑ i ∈ s,g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact P.zero
  | @insert i s n ih =>
    rw [Finset.sum_insert n,Finset.sum_insert n]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j u=>h j (Finset.mem_insert_of_mem u))

theorem top {n : ℕ} (k : Value P (ψ X) (coordinate K)) (d : p.natDegree ≤ n)
    (h : ∀ i : ℕ, i ≤ n → ∃ u, Value P (ψ (C (p.coeff i))) (scalar K u)) :
    ∃ B : K[X], Value P (ψ p) (put K B) ∧ B.natDegree ≤ n ∧
      Value P (ψ (C (p.coeff n))) (scalar K (B.coeff n)) := by
  choose! c hc using h
  let B:=∑ i ∈ Finset.range (n+1),C (c i)*X^i
  refine ⟨B,?_,?_,?_⟩
  · unfold B
    rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le d),map_sum,map_sum]
    apply sums
    intro i l
    rw [map_mul,map_pow,map_mul,map_pow]
    exact (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp l))).mul (k.pow i)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i u
    simp only [B,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range]
    split <;> first | rfl | omega
  simp only [B,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,Finset.mem_range,
    Nat.lt_succ_self,ite_true]
  exact hc n (le_refl _)

end
end Three.TurnRead
