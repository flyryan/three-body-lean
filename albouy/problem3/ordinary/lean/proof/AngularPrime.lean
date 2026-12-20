import ProductPrime

/-! Sum of squares of an onto triple of homogeneous linear forms.
The rank argument works over fields that have a square root of −1. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {p q : Poly E} {L : V (Poly E)}

lemma linear_zero {p : Poly E} (h : Hom 1 p) : eval 0 p=0 := by
  rw [MvPolynomial.eval_zero]
  change p.coeff 0=0
  by_contra e
  have a := h e
  simp at a

def linValue (p : Poly E) (h : Hom 1 p) : Vel E →ₗ[E] E :=
  affinePart p h.totalDegree_le

lemma linValue_apply (p : Poly E) (h : Hom 1 p) (x : Vel E) :
    linValue p h x=eval x p := by
  change eval x p-eval 0 p=_
  rw [linear_zero h,sub_zero]

def linTriple (L : V (Poly E)) (h : WeightV 1 L) : Vel E →ₗ[E] V E :=
  LinearMap.pi fun i => linValue (L i) (h i)

lemma linTriple_apply (L : V (Poly E)) (h : WeightV 1 L) (x : Vel E) :
    linTriple L h x=eval x ∘ L := funext fun i => linValue_apply (L i) (h i) x

def Onto (L : V (Poly E)) := ∀ r : V E, ∃ x : Vel E, eval x ∘ L=r

lemma Onto.surj (a : Onto L) (h : WeightV 1 L) : Function.Surjective (linTriple L h) := by
  intro v
  obtain ⟨x,t⟩ := a v
  exact ⟨x,(linTriple_apply _ _ _).trans t⟩

lemma Onto.nonzero (a : Onto L) : L ⋆₃ L≠0 := by
  obtain ⟨x,t⟩ := a (unit 0)
  intro z
  have h := congrArg (eval x) z
  rw [map_dot,t,unit_dot,map_zero] at h
  simp [unit] at h

lemma pair_direction (d : p.totalDegree≤1) (e : q.totalDegree≤1)
    {A : Vel E →ₗ[E] V E} (a : Function.Surjective A) :
    ∃ w : Vel E, A w≠0 ∧ ∀ x, eval (x+w) (p*q)=eval x (p*q) := by
  obtain ⟨B,b⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr a)
  let G : V E →ₗ[E] (Fin 2 → E) := LinearMap.pi ![(affinePart p d).comp B,(affinePart q e).comp B]
  have k : G.ker≠⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi,Module.finrank_pi];simp)
  obtain ⟨w,t,z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot k
  have y := LinearMap.mem_ker.mp t
  have hp : eval (B w) p-eval 0 p=0 := congrFun y 0
  have hq : eval (B w) q-eval 0 q=0 := congrFun y 1
  refine ⟨B w,by rwa [←LinearMap.comp_apply,b,LinearMap.id_apply],fun x => ?_⟩
  rw [map_mul,map_mul,show eval (x+B w) p=eval x p by linear_combination affine_add d x (B w)+hp,
    show eval (x+B w) q=eval x q by linear_combination affine_add e x (B w)+hq]

theorem Onto.prime [CharZero E] (a : Onto L) (h : WeightV 1 L) : Prime (L ⋆₃ L) := by
  have d := hom_deg (h.dot h) a.nonzero
  apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
  refine ⟨fun k => ?_,?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.mp k).2
    omega
  intro p q r
  have n := r.symm.trans_ne a.nonzero
  have u := left_ne_zero_of_mul n
  have v := right_ne_zero_of_mul n
  by_contra! no
  rw [r,totalDegree_mul_of_isDomain u v] at d
  have np := poly_high u no.1
  have nq := poly_high v no.2
  let A := linTriple L h
  obtain ⟨w,nw,m⟩ := pair_direction (p:=p) (q:=q) (by omega) (by omega) (a.surj h)
  have t (x : Vel E) : (A x+A w) ⋆₃ (A x+A w)=A x ⋆₃ A x := by
    rw [←map_add]
    unfold A
    rw [linTriple_apply,linTriple_apply,←map_dot,←map_dot,r,m]
  have z := t 0
  rw [map_zero,zero_add,zero_dot] at z
  apply nw
  funext i
  obtain ⟨x,e⟩ := a.surj h (unit i)
  have s := t x
  rw [show A x=unit i from e,add_dot,dot_add,dot_add,z,unit_dot,unit_dot,dot_unit] at s
  change (A w) i=0
  apply mul_left_cancel₀ (two_ne_zero (α:=E))
  linear_combination s

theorem RegularPair.of_onto [CharZero E] {T : Poly E} (t : Hom 2 T)
    (u : ∀ c : E, Wide (T-C c)) (a : Onto L) (h : WeightV 1 L) :
    RegularPair T (L ⋆₃ L) := by
  refine ⟨t,u,h.dot h,a.prime h,?_⟩
  have k : Wide T := by simpa using u 0
  rintro ⟨v,r⟩
  have n := right_ne_zero_of_mul (r.symm.trans_ne k.nz)
  have d := t.totalDegree_le
  rw [r,totalDegree_mul_of_isDomain a.nonzero n,hom_deg (h.dot h) a.nonzero] at d
  have w := unit_degree n (by omega)
  have y : T∣L ⋆₃ L-C 0 := by
    rw [map_zero,sub_zero]
    exact w.dvd_mul_right.mp (show T∣(L ⋆₃ L)*v by rw [←r])
  exact k.not_dvd L (fun i => (h i).totalDegree_le) 0
    (by rw [map_zero,sub_zero];exact a.nonzero) y
end
end Three
