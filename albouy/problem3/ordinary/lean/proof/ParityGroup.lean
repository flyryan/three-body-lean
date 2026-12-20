import ParityTransport

/-! Root reversals commute on the generated field. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j l : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}
variable {B : Subring K} {ρ : Fin 3 → K} [CharZero K]
    (s : Branch.Roots B ρ σ) (h : generated B ρ) (k : FieldInside B) (q : Indep B ρ)
include s


omit [CharZero K] in
lemma root (i) : signed σ i (ρ i) := by
  intro j
  by_cases l : j=i
  · subst j
    rw [s.neg,ite_eq_left rfl]
  · rw [s.other j i l,ite_eq_right l]

include h k q

omit s in
lemma determined {f g : K →+* K} (a : ∀ x∈B, f x=g x) (l : ∀ i, f (ρ i)=g (ρ i)) :
    ∀ x, f x=g x := by
  have m : tower q≤f.eqLocus g :=
    tower_le q (fun _ b => a _ b) (l 0) (l 1) (l 2)
  exact fun x => m (h.span k q x)

lemma commute : Commuting σ := by
  constructor
  · intro i
    apply determined h k q (f:=(σ i).comp (σ i)) (g:=RingHom.id K)
    · intro x l
      rw [RingHom.comp_apply,s.fix i _ l,s.fix i _ l,RingHom.id_apply]
    · intro j
      rw [RingHom.comp_apply,RingHom.id_apply]
      by_cases e : i=j
      · subst j;rw [s.neg,map_neg,s.neg,neg_neg]
      · rw [s.other i j e,s.other i j e]
  · intro i j
    apply determined h k q (f:=(σ i).comp (σ j)) (g:=(σ j).comp (σ i))
    · intro x l
      simp only [RingHom.comp_apply,s.fix i _ l,s.fix j _ l]
    · intro m
      simp only [RingHom.comp_apply]
      by_cases a : i=m
      · subst i
        by_cases b : j=m
        · subst j;rfl
        · rw [s.other j m b,s.neg,map_neg,s.other j m b]
      · by_cases b : j=m
        · subst j;rw [s.neg,map_neg,s.other i m a,s.neg]
        · rw [s.other j m b,s.other i m a,s.other j m b]

lemma rational (l : fixed σ x) : x∈B := by
  have v : tower q≤cover B ρ :=
    tower_le q (Branch.base _ _) (cover_root _ _ _) (cover_root _ _ _) (cover_root _ _ _)
  exact Branch.descend s (v (h.span k q x)) l

end
end Three.Parity
