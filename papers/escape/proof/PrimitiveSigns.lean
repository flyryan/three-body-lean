import PrimitiveSlope

/-! The derivative along a constant direction respects all three root signs. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}
variable (M : P.Model ι.range)
include M
variable (l : P.Ray z D) (b : ∀ v∈ι.range, D v=0)
include l b
variable (s : Branch.Roots M.cart P.ρ σ) (w : z∈ι.range)
include s w


lemma commute (i : Fin 3) (x : K) : D (σ i x)=σ i (D x) := by
  have a : Rule (σ i) (D ∘ σ i) := l.law.pre _
  have c : Rule (σ i) (σ i ∘ D) := l.law.post _
  have h : D ∘ σ i=σ i ∘ D := by
    apply M.ext a c
    · intro v t
      simp only [Function.comp_apply,s.fix i _ (M.inside.sub t),b v t,map_zero]
    all_goals
      simp only [Function.comp_apply,s.fix i _ M.inside.x,s.fix i _ M.inside.r,
        s.fix i _ M.inside.y,s.fix i _ M.inside.d,l.dx,l.dr,l.dy,l.dd,t,ZPlane.Body.s,
        map_add,map_sub,map_mul,map_neg,s.fix i _ (M.inside.sub w)]
  exact congrFun h x

lemma select (r : D y=part σ i x) :
    ∃ a, D a=part σ i x ∧ P.ρ i*a∈M.cart := by
  let v := part σ i y/8
  have e := character (symmetries M s) i y
  have u : signed σ i v := by
    intro j
    rw [show v=part σ i y/8 from rfl,map_div₀,map_ofNat,e j]
    split
    · exact neg_div _ _
    · rfl
  refine ⟨v,?_,descended M s (product (Parity.root s i) u)⟩
  apply quotient l.law (by norm_num : (8:K)≠0) (b _ ⟨8,map_ofNat ι 8⟩)
  rw [diff l.law (commute M l b s w),r,pass (character (symmetries M s) i x)]
  simp [mul_comm]

end
end Three.Primitive
