import LineNormalsWeight

/-! Embedding the physical slopes into the coefficient field -/
namespace Three.LineNormals
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare ComplexConjugate
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {N : ℕ} {c : ℕ → E} {A B F : Ray ℂ} {S : Subring K} {x y : ℂ} {r s t : ℝ}


def lift (ι : ℂ →+* K) (A : Ray ℂ) : Ray K := ⟨ι A.a,ι A.r⟩

omit [CharZero K] in
lemma total_lift (ι : ℂ →+* K) (A B F : Ray ℂ) :
    ι (total A B F) = total (lift ι A) (lift ι B) (lift ι F) := by
  simp only [total,pair,lift,map_add,map_div₀,map_mul,map_sub]

variable (ι : ℂ →+* K) (l : ∀ u, δ (ι u) = 0)
include l

omit [CharZero K] in
lemma fixed (a : valid A) : (lift ι A).Fixed δ :=
  ⟨(map_ne_zero_iff ι ι.injective).mpr a.1,(map_ne_zero_iff ι ι.injective).mpr a.2.1,l _,l _⟩

omit [CharZero K] in
lemma good (e : δ z = 1) (d : δ b = 0) (i : independent x y)
    (a : 0 < r) (f : 0 < s) (j : 0 < t) :
    LineTriple.Good δ z b (lift ι (ray x r)) (lift ι (ray y s)) (lift ι (ray (x+y) t)) :=
  ⟨e,d,fixed ι l (proper i.left a),fixed ι l (proper i.flip.left f),
    fixed ι l (proper i.last.left j),ι.injective.ne (slope i),ι.injective.ne (slope i.next),
    ι.injective.ne (slope i.last)⟩

end
end Three.LineNormals
