import ExitPoleLocal

/-! No denominator survives for a squarefree multiplier over the constant field. -/
namespace Three.ExitPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial 
variable {K : Type} [Field K] [CharZero K] {p q N P B : K[X]} {a : K} {j : ℕ}
  {E : Type} [Field E] {D : E → E} {x : E} {φ : K[X] →+* E} {ι : FieldOf K →+* E}


theorem constant [IsAlgClosed K] (s : simple N) (c : IsRelPrime p q) (v : q ≠ 0)
    (e : equation j N P p q) : q.degree=0 := by
  by_contra h
  obtain ⟨a,r⟩ := IsAlgClosed.exists_root q h
  have t : eval a p≠0 := fun k=>not_isUnit_X_sub_C a
    (c (dvd_iff_isRoot.mpr k) (dvd_iff_isRoot.mpr r))
  obtain ⟨u,w,b⟩:=q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd v a
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos v).mpr r).ne'
  rw [hk] at w
  exact simple_pole s t (fun d=>b (dvd_iff_isRoot.mpr d)) e w

end
end Three.ExitPole
