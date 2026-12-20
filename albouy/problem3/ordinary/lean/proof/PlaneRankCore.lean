import SpinReadFinal

/-! At height two the two plane equations enforce every column change. -/
namespace Three.PlaneRank
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Frame RealPhase.Fibre SpinRead MvPolynomial
variable {J : Ideal R} {D : R → R} {n : V ℝ} {a b c e : ℝ}


open Symmetry

lemma shift (d : Law D) (t : ∀ r, D (C r)=0) (x y : R)
    (a b : ℝ) (k : ℕ) :
    D^[k] (C a*x+C b*y)=C a*D^[k] x+C b*D^[k] y := by
  induction k with
  | zero => rfl
  | succ j h =>
    rw [Function.iterate_succ_apply',h,d.add,prodD d,prodD d,t,t,zero_mul,zero_mul,
      zero_add,zero_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma stable (p : J.IsPrime) (u : J.height≤2)
    (k : (C ∘ n) ⋆₃ (C ∘ n)∉J)
    (x : (C ∘ n) ⋆₃ Xd∈J) (y : (C ∘ n) ⋆₃ Yd∈J) :
    Restriction.Holds J a b c e := by
  let U : V R := (C a : R) • Xd+(C b : R) • Yd
  let W : V R := (C c : R) • Xd+(C e : R) • Yd
  let T := derivVec (pack U W)
  have d : Law T := deriv_law _
  have i : T ∘ Xd=U := funext fun j => derivVec_X (pack U W) (Sum.inl j)
  have j : T ∘ Yd=W := funext fun j => derivVec_X (pack U W) (Sum.inr j)
  have t (r) : T (C r)=0 := derivVec_C _ _
  let N : V R := C ∘ n
  have o : T ∘ N=0 := funext fun j => t (n j)
  have m (s : ℕ) : T^[s] (N ⋆₃ Xd)∈J ∧ T^[s] (N ⋆₃ Yd)∈J := by
    induction s with
    | zero => exact ⟨x,y⟩
    | succ s ih =>
      constructor
      · rw [Function.iterate_succ_apply,dif_dot d,o,i,zero_dot,zero_add,
          show U=(C a:R) • Xd+(C b:R) • Yd from rfl,dot_add,dot_mul,dot_mul,shift d t]
        exact J.add_mem (J.mul_mem_left _ ih.1) (J.mul_mem_left _ ih.2)
      rw [Function.iterate_succ_apply,dif_dot d,o,j,zero_dot,zero_add,
        show W=(C c:R) • Xd+(C e:R) • Yd from rfl,dot_add,dot_mul,dot_mul,shift d t]
      exact J.add_mem (J.mul_mem_left _ ih.1) (J.mul_mem_left _ ih.2)
  refine ⟨T,d,t,?_,fun r => congrFun i r,fun r => congrFun j r⟩
  intro f r
  by_contra l
  have q := core_prime (C : ℝ →+* R) d p
  have b := Tilt.two_dots q n (fun z => k (core_le d J z)) (fun s => (m s).1) (fun s => (m s).2)
  have v := (Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d r l)).trans u
  exact (by norm_num : ¬(2:ℕ∞)+1≤2) ((add_le_add_left b 1).trans v)

end
end Three.PlaneRank
