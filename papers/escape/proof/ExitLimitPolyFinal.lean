import ExitLimitPolyDominant

/-! Exactness tests in the trivial and double-sign parts of the rational subfield. -/
namespace Three.ExitLimitPoly
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole
variable {K : Type} [Field K] [CharZero K] {N P B L T : K[X]}
  {E : Type} [Field E] {D : E → E} {x : E} {ι : FieldOf K →+* E}


theorem scalar [IsAlgClosed K] (l : Law D)
    (d : D (polyMap ι X)=1) (b : ∀ a,D (polyMap ι (C a))=0)
    (s : simple N) (r : x ∈ ι.fieldRange) (n : 2≤N.natDegree)
    (a : K) (g : polyMap ι N*D x=polyMap ι (C a)) : a=0 := by
  have v : law (polyMap ι) D 0 N (C a) x := by
    unfold law
    rw [Nat.cast_zero,zero_mul,zero_mul,sub_zero,mul_assoc,g]
  obtain ⟨B,_,h⟩ := ExitPole.polynomial l d b s r v
  rw [Nat.cast_zero,zero_mul,zero_mul,sub_zero,mul_assoc] at h
  have j : N*derivative B+(0:K[X])*B=C a := by
    rw [zero_mul,add_zero]
    exact mul_left_cancel₀ (by norm_num : (2:K[X])≠0) h
  have q := low (by simpa using n) (by simpa using n) j
  rw [q,derivative_C,mul_zero,zero_mul,zero_add] at j
  exact C_injective (by simpa using j.symm : C a = C 0)

theorem double [IsAlgClosed K] (l : Law D)
    (d : D (polyMap ι X)=1) (b : ∀ a,D (polyMap ι (C a))=0)
    (s : simple N) (r : x ∈ ι.fieldRange) (n : L≠0) (h : L ∣ N)
    (t : 2*N*derivative L-derivative N*L=2*L*T)
    (k : T.natDegree+2≤N.natDegree) (c : P.natDegree+2≤N.natDegree)
    (e : 2*polyMap ι N*D x-polyMap ι (derivative N)*x=2*polyMap ι (L*P)) :
    ∃ a : K,P=T*C a := by
  have y : law (polyMap ι) D 1 N (L*P) x := by simpa [law] using e
  obtain ⟨B,_,g⟩ := ExitPole.polynomial l d b s r y
  rw [Nat.cast_one,one_mul] at g
  exact factor s n h t k c g

end
end Three.ExitLimitPoly
