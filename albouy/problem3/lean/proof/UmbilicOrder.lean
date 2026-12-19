import UmbilicModel

/-! Elementary ordered-field facts and the horizontal pair of
linearly independent collision directions. -/
namespace Three.Umbilic
noncomputable section

variable {E : Type} [Field E] {x y u : V E} {a b : E}

lemma first_pair (f : x 2=0) (g : y 2=0) (d : (x ×₃ y) 2≠0)
    (l : x ⋆₃ u=0) (r : y ⋆₃ u=0) : u 0=0 ∧ u 1=0 := by
  change x 0*y 1-x 1*y 0≠0 at d
  simp only [dot3,f,g,zero_mul,add_zero] at l r
  constructor
  · apply (mul_eq_zero.mp (show (x 0*y 1-x 1*y 0)*u 0=0 by
      linear_combination y 1*l-x 1*r)).resolve_left d
  exact (mul_eq_zero.mp (show (x 0*y 1-x 1*y 0)*u 1=0 by
    linear_combination x 0*r-y 0*l)).resolve_left d

lemma components (p : x 0=0) (q : x 1=0) (r : x 2=0) : x=0 := by
  funext i;fin_cases i
  · exact p
  · exact q
  exact r

lemma axis (x y : V E) (h : x 0=0) (k : x 1=0) :
    x ⋆₃ y=x 2*y 2 := by rw [dot3,h,k,zero_mul,zero_mul,zero_add,zero_add]

lemma separated {z : V E} (t : z 2≠0) (f : x 2=0) (g : y 2=0)
    (d : (x ×₃ y) 2≠0) (l : x ⋆₃ u=0) (r : y ⋆₃ u=0) (s : z ⋆₃ u=0) : u=0 := by
  obtain ⟨p,q⟩ := first_pair f g d l r
  rw [dot_comm,axis _ _ p q] at s
  exact components p q ((mul_eq_zero.mp s).resolve_right t)

section Order
variable [LinearOrder E] [IsStrictOrderedRing E]

lemma nn (x : V E) : 0≤x ⋆₃ x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma pos (h : x≠0) : 0<x ⋆₃ x := by
  by_contra! t
  have z := le_antisymm t (nn x)
  have k := (add_eq_zero_iff_of_nonneg (add_nonneg (mul_self_nonneg (x 0))
    (mul_self_nonneg (x 1))) (mul_self_nonneg (x 2))).mp z
  have q := (add_eq_zero_iff_of_nonneg (mul_self_nonneg (x 0)) (mul_self_nonneg (x 1))).mp k.1
  exact h (components (mul_self_eq_zero.mp q.1) (mul_self_eq_zero.mp q.2)
    (mul_self_eq_zero.mp k.2))

lemma det_pos (h : x ×₃ y≠0) : 0<x ⋆₃ x * (y ⋆₃ y)-(x ⋆₃ y)^2 := by
  rw [←cross_sq]
  exact pos h

lemma strict (i : x ⋆₃ x=1) (j : y ⋆₃ y=1) (k : (x ×₃ y) 2≠0) :
    -1<x ⋆₃ y ∧ x ⋆₃ y<1 := by
  have n := det_pos (show x ×₃ y≠0 from fun z => k (congrFun z 2))
  rw [i,j] at n
  constructor <;> nlinarith [sq_nonneg (x ⋆₃ y-1),sq_nonneg (x ⋆₃ y+1)]

end Order
end
end Three.Umbilic
