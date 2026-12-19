import LevelReach

/-! A quadratic needing more than three affine measurements is
irreducible. No sum of three affine squares minus a constant can
be divisible by it unless that difference vanishes identically. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {p f : Poly E}

def Wide (p : Poly E) :=
  ∀ u : V (Poly E), (∀ i, (u i).totalDegree≤1) →
    ∃ x y : Idx → E, (∀ i, eval x (u i)=eval y (u i)) ∧ eval x p≠eval y p

lemma Wide.high (a : Wide p) : 2≤p.totalDegree := by
  by_contra! h
  obtain ⟨_,_,b,d⟩ := a (fun _ => p) (fun _ => Nat.le_of_lt_succ h)
  exact d (b 0)

lemma Wide.nz (a : Wide p) : p≠0 := by
  intro z
  simpa [z] using a.high

theorem Wide.prime (a : Wide p) (d : p.totalDegree≤2) : Prime p := by
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro h
    have := (isUnit_iff_totalDegree_of_isReduced.mp h).2
    have := a.high
    omega
  intro f g e
  have ne := e.symm.trans_ne a.nz
  have nf := left_ne_zero_of_mul ne
  have ng := right_ne_zero_of_mul ne
  rw [e,totalDegree_mul_of_isDomain nf ng] at d
  by_cases z : f.totalDegree=0
  · exact Or.inl (unit_degree nf z)
  by_cases t : g.totalDegree=0
  · exact Or.inr (unit_degree ng t)
  obtain ⟨x,y,b,u⟩ := a ![f,g,g] (by intro i;fin_cases i <;> simp <;> omega)
  apply False.elim
  apply u
  rw [e,map_mul,map_mul,show eval x f=eval y f from b 0,show eval x g=eval y g from b 1]

lemma quad_bound {f g : Poly E} (a : f.totalDegree≤1) (b : g.totalDegree≤1) :
    (f*g).totalDegree≤2 := le_trans (totalDegree_mul _ _) (add_le_add a b)

lemma wide_sq_bound (u : V (Poly E)) (d : ∀ i, (u i).totalDegree≤1) (s : E) :
    (u ⋆₃ u-C s).totalDegree≤2 := by
  have e i := quad_bound (d i) (d i)
  exact (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ((totalDegree_add _ _).trans (max_le (e 0) (e 1))) (e 2))) (by simp))

theorem Wide.not_dvd (a : Wide p) (u : V (Poly E)) (d : ∀ i, (u i).totalDegree≤1)
    (s : E) (n : u ⋆₃ u-C s≠0) : ¬p∣u ⋆₃ u-C s := by
  rintro ⟨f,e⟩
  have h := wide_sq_bound u d s
  have k := right_ne_zero_of_mul (e.symm.trans_ne n)
  rw [e,totalDegree_mul_of_isDomain a.nz k] at h
  have z : f.totalDegree=0 := by have := a.high;omega
  obtain ⟨x,y,b,v⟩ := a u d
  have c := totalDegree_eq_zero_iff_eq_C.mp z
  have w : eval x f=eval y f := by rw [c,eval_C,eval_C]
  have t : eval y f≠0 := (unit_degree k z).map (eval y) |>.ne_zero
  apply v
  apply mul_right_cancel₀ t
  have eq : eval x (p*f)=eval y (p*f) := by
    rw [←e,map_sub,map_sub,eval_C,eval_C,map_dot,map_dot]
    rw [show eval x ∘ u=eval y ∘ u from funext b]
  rwa [map_mul,map_mul,w] at eq

lemma affine_smul {p : Poly E} (d : p.totalDegree≤1) (a : E) (x : Idx → E) :
    eval (a • x) p-eval 0 p=a*(eval x p-eval 0 p) := by
  rw [p.as_sum,map_sum,map_sum,map_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he := (le_totalDegree hk).trans d
  rcases le_iff_eq_or_lt.mp he with e|l
  · obtain ⟨i,rfl⟩ := (Finsupp.sum_eq_one_iff k).mp e
    simp only [eval_monomial]
    simp [Finsupp.prod_single_index]
    ring
  · have e : (monomial k (p.coeff k):Poly E).totalDegree=0 :=
      Nat.eq_zero_of_le_zero ((totalDegree_monomial_le _ _).trans (Nat.le_of_lt_succ l))
    rw [totalDegree_eq_zero_iff_eq_C.mp e]
    simp

def affinePart (p : Poly E) (d : p.totalDegree≤1) : (Idx → E) →ₗ[E] E where
  toFun x := eval x p-eval 0 p
  map_add' x y := by linear_combination affine_add d x y
  map_smul' a x := affine_smul d a x

lemma five_linear (u : V ((Idx → E) →ₗ[E] E)) (b t : (Idx → E) →ₗ[E] E) :
    ∃ x, x≠0 ∧ b x=0 ∧ t x=0 ∧ ∀ i, u i x=0 := by
  let F : (Idx → E) →ₗ[E] (Fin 5 → E) := LinearMap.pi ![b,t,u 0,u 1,u 2]
  have k : F.ker≠⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi,Module.finrank_pi];simp [Idx])
  obtain ⟨x,h,z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have e := LinearMap.mem_ker.mp h
  exact ⟨x,z,congrFun e 0,congrFun e 1,fun i => by
    fin_cases i
    · exact congrFun e 2
    · exact congrFun e 3
    · exact congrFun e 4⟩
end
end Three
