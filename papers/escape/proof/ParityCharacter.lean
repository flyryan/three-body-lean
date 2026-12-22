import ParityFilter

/-! The selected part changes sign at one root and is fixed at the other two. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j l : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}


lemma step (a : Commuting σ) (i j : Fin 3) (x : K) :
    σ j (sieve σ i j x)=if j=i then -sieve σ i j x else sieve σ i j x := by
  unfold sieve
  split
  · rw [map_sub,a.twice];ring
  · rw [map_add,a.twice];ring

lemma previous (a : Commuting σ) (l : Fin 3)
    (h : σ j x=if j=i then -x else x) :
    σ j (sieve σ i l x)=if j=i then -sieve σ i l x else sieve σ i l x := by
  unfold sieve
  split <;> simp only [map_add,map_sub,a.swap j l,h]
  all_goals split <;> simp only [map_neg];ring

lemma character (a : Commuting σ) (i : Fin 3) (x : K) : signed σ i (part σ i x) := by
  intro j
  fin_cases j
  · exact previous a 2 (previous a 1 (step a i 0 x))
  · exact previous a 2 (step a i 1 _)
  · exact step a i 2 _

lemma product (v : signed σ i x) (w : signed σ i y) : fixed σ (x*y) := by
  intro j
  rw [map_mul,v j,w j]
  split <;> ring

lemma vanish (i : Fin 3) (h : fixed σ x) : part σ i x=0 := by
  fin_cases i <;> norm_num [part,sieve,h 0,h 1,h 2]

lemma pass (k : signed σ i x) (j : Fin 3) :
    part σ j x=if j=i then 8*x else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [part,sieve,k 0,k 1,k 2] <;> ring

end
end Three.Parity
