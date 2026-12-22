import LineAverageRead

/-! Count the exceptional branches with their multiplicities. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


theorem cast (K : Type*) [Field K] [CharZero K] (F : Fin (n+1) → ℚ) :
    avg (fun j => (F j:K)) = ((avg F : ℚ):K) := by
  exact (avg_map (Rat.castHom K) F).symm

theorem nonnegative {F : Fin (n+1) → ℚ} (h : ∀ i, 0≤F i) :
    0 ≤ avg F ∧ (avg F = 0 → ∀ i, F i=0) := by
  have n' : (n:ℚ)+1 ≠ 0 := size ℚ n
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity),?_⟩
  intro e i
  have g : ∑ i, F i=0 := by rw [LineAverage.sum F,e,mul_zero]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp g i (Finset.mem_univ i)

theorem less {F : Fin (n+1) → ℚ} (h : ∀ i, F i < 1) : avg F < 1 := by
  rw [avg,div_lt_iff₀ (by positivity : (0:ℚ)<n+1)]
  have s := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin (n+1)))
      (f:=F) (g:=fun _ => (1:ℚ)) (fun i _ => h i)
  simpa using s

variable {a b c : K}

def term (a b c W X : K) :=
  -4*b-c*(X+2*c)/(a+c) + (3/2*(5*b+c^2/(a+c)))*W

theorem weighted (F : Fin (n+1) → ℚ) (X : Fin (n+1) → K) :
    avg (fun i => LineWall.cap a c (F i:K)) = LineWall.cap a c ((avg F : ℚ):K) ∧
    avg (fun i => term a b c (F i:K) (X i)) = term a b c ((avg F : ℚ):K) (avg X) := by
  constructor
  · unfold LineWall.cap
    simp_rw [mul_comm _ (a+c)]
    rw [avg_mul,avg_sub,avg_const,avg_div,avg_mul,cast]
  unfold term
  rw [avg_add,avg_sub,avg_const,avg_div,avg_mul,avg_add,avg_const,avg_mul,cast]

end
end Three.LineAverage
