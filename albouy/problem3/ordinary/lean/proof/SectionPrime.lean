import AffineSection

/-! On an affine angular fiber the kinetic equation remains prime if
the kinetic form is anisotropic over the coefficient field. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] [CharZero E] {T : Poly E} {L : V (Poly E)}
    (u : SpatialForms T L) (s : SectionL L) (z : V E) (b : E)

include u
lemma no_flat_factor (h : ∀ v, eval v T=0 → v=0) (f g : Poly E)
    (a : f.totalDegree≤1) (c : g.totalDegree≤1) :
    s.project z (T-C b) ≠ f*g := by
  intro eq
  obtain ⟨v,w⟩ := u.onto z
  obtain ⟨r,n,k,l,e⟩ := five_linear (fun i => linValue (L i) (u.angular i))
    (affinePart f a) (affinePart g c)
  have van : u.measure r=0 := funext e
  have atLine (t : E) : eval (v+t • r) ∘ L=z := by
    rw [←u.observe,map_add,map_smul,van,smul_zero,add_zero,u.observe,w]
  have same (t : E) : eval (v+t • r) (T-C b)=eval v (T-C b) := by
    have dif {p : Poly E} {j : p.totalDegree≤1} (d : affinePart p j r=0) :
        eval (v+t • r) p=eval v p := by
      have m : affinePart p j (v+t • r)=affinePart p j v := by
        rw [map_add,map_smul,d,smul_zero,add_zero]
      exact sub_left_inj.mp m
    have u₁ := s.agrees z (φ:=eval (v+t • r))
      (fun i => (congrFun (atLine t) i).trans (eval_C _).symm)
    have u₂ := s.agrees z (φ:=eval v) (fun i => (congrFun w i).trans (eval_C _).symm)
    rw [←u₁,←u₂,RingHom.comp_apply,RingHom.comp_apply,eq,map_mul,map_mul,dif k,dif l]
  have e₁ := same 1
  have e₂ := same (-1)
  rw [map_sub,map_sub,u.bilinear,eval_C,eval_C] at e₁ e₂
  apply n
  apply h
  linear_combination e₁ / 2 + e₂ / 2

theorem prime_section (h : ∀ v, eval v T=0 → v=0) : Prime (s.project z (T-C b)) := by
  have nf := no_flat_factor u s z b h
  have nz : s.project z (T-C b)≠0 := fun w => nf 0 0 (by simp) (by simp) (by simp [w])
  have d : (s.project z (T-C b)).totalDegree≤2 := (s.degree z _).trans
    ((totalDegree_sub _ _).trans (max_le u.kinetic.totalDegree_le (by simp)))
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro e
    have t := (isUnit_iff_totalDegree_of_isReduced.mp e).2
    exact nf _ 1 (by rw [t];decide) (by simp) (mul_one _).symm
  intro f g e
  have ne := e.symm.trans_ne nz
  have a := left_ne_zero_of_mul ne
  have c := right_ne_zero_of_mul ne
  rw [e,totalDegree_mul_of_isDomain a c] at d
  by_cases x : f.totalDegree=0
  · exact Or.inl (unit_degree a x)
  by_cases y : g.totalDegree=0
  · exact Or.inr (unit_degree c y)
  exact False.elim (nf f g (by omega) (by omega) e)

#print axioms prime_section
end
end Three
