import LineTripleFinal

/-! Substitution at a finite collision without choosing a residue field -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


def Value (φ : K[X] →+* E) (z : K) (A : Ray K) (x : E) (s : K) : Prop :=
  Multiple (ringAt φ z A) (A.u φ z) (x-φ (C s))

lemma imageC (φ : K[X] →+* E) (z : K) (A : Ray K) (s : K) : φ (C s) ∈ ringAt φ z A :=
  image _ (prime_X_sub_C _) _

lemma Value.scalar (φ : K[X] →+* E) (z : K) (A : Ray K) (s : K) :
    Value φ z A (φ (C s)) s :=
  ⟨0,(ringAt φ z A).zero_mem,by rw [sub_self,mul_zero]⟩

lemma Value.integer (φ : K[X] →+* E) (z : K) (A : Ray K) (n : ℕ) :
    Value φ z A (n:E) (n:K) := by
  simpa only [map_natCast] using Value.scalar φ z A (n:K)

lemma Value.sub (p : Value φ z A x s) (q : Value φ z A y t) : Value φ z A (x-y) (s-t) := by
  obtain ⟨u,h,e⟩ := p
  obtain ⟨v,g,f⟩ := q
  refine ⟨_, (ringAt φ z A).sub_mem h g, ?_⟩
  rw [map_sub,map_sub]
  linear_combination e - f

lemma Value.add (p : Value φ z A x s) (q : Value φ z A y t) : Value φ z A (x+y) (s+t) := by
  obtain ⟨u,h,e⟩ := p
  obtain ⟨v,g,f⟩ := q
  refine ⟨_, (ringAt φ z A).add_mem h g, ?_⟩
  rw [map_add,map_add]
  linear_combination e + f

lemma Value.reg (p : Value φ z A x s) : x ∈ ringAt φ z A := by
  obtain ⟨u,h,e⟩ := p
  rw [sub_eq_iff_eq_add.mp e]
  exact (ringAt φ z A).add_mem ((ringAt φ z A).mul_mem (image _ (prime_X_sub_C _) _) h)
    (imageC _ _ _ _)

lemma Value.mul (p : Value φ z A x s) (q : Value φ z A y t) : Value φ z A (x*y) (s*t) := by
  have m := q.reg
  obtain ⟨u,h,e⟩ := p
  obtain ⟨v,g,f⟩ := q
  let R := ringAt φ z A
  refine ⟨_,R.add_mem (R.mul_mem h m) (R.mul_mem (imageC φ z A s) g),?_⟩
  rw [map_mul,map_mul]
  linear_combination y*e + φ (C s)*f

lemma Value.square (p : Value φ z A x s) : Value φ z A (x^2) (s^2) := by
  rw [sq,sq]; exact p.mul p

end
end Three.LineCompare
