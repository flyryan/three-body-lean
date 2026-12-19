import PlusI

/-! Adding i to the coefficient field before taking a polynomial
quotient gives the same ring as adjoining i to that quotient. -/
namespace Three.PlusI
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] [Fact (∀ r : E, r^2≠ -1+0*r)]

def extendP (E : Type) [Field E] [Fact (∀ r : E, r^2≠ -1+0*r)] :
    Poly E →+* Poly (PlusI E) := MvPolynomial.map (inc E)

lemma extend_C (x : E) : extendP E (C x)=C (inc E x) := map_C _ _
lemma extend_X (i) : extendP E (X i)=X i := map_X _ _

theorem split_poly (p : Poly (PlusI E)) :
    ∃ x y : Poly E, p=extendP E x+extendP E y*C (j E) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    exact ⟨C z.re,C z.im,by rw [extend_C,extend_C,←map_mul,←map_add,pieces]⟩
  | add x y u v =>
    obtain ⟨a,b,rfl⟩ := u
    obtain ⟨c,d,rfl⟩ := v
    exact ⟨a+c,b+d,by rw [map_add,map_add,add_mul,add_add_add_comm]⟩
  | mul_X p i u =>
    obtain ⟨a,b,rfl⟩ := u
    exact ⟨a*X i,b*X i,by rw [map_mul,map_mul,extend_X,add_mul,mul_right_comm (extendP E b)]⟩

variable (F : Poly E)
def splitMap : Poly (PlusI E) →+* PlusI (hypersurface F) :=
  eval₂Hom (across ((cut F).comp C)) (fun i => inc _ (cut F (X i)))

lemma split_real (p : Poly E) :
    splitMap F (extendP E p)=inc _ (cut F p) := by
  have e : (splitMap F).comp (extendP E)=(inc _).comp (cut F) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      rw [RingHom.comp_apply,extend_C,splitMap,eval₂Hom_C,across_inc,RingHom.comp_apply,
        RingHom.comp_apply]
    · intro i
      rw [RingHom.comp_apply,extend_X,splitMap,eval₂Hom_X',RingHom.comp_apply]
  exact DFunLike.congr_fun e p

omit [Fact (∀ r : E, r^2≠ -1+0*r)] in
lemma split_j : splitMap F (C (j E))=j _ := by
  rw [splitMap,eval₂Hom_C,across_j]

lemma split_kernel (p : Poly (PlusI E)) :
    splitMap F p=0 ↔ extendP E F ∣ p := by
  constructor
  · intro h
    obtain ⟨x,y,rfl⟩ := split_poly p
    rw [map_add,map_mul,split_real,split_real,split_j,piece_zero,cut_zero,cut_zero] at h
    exact dvd_add (map_dvd _ h.1) (dvd_mul_of_dvd_left (map_dvd _ h.2) _)
  · rintro ⟨u,rfl⟩
    rw [map_mul,split_real,cut_self,map_zero,zero_mul]

def splitCut : hypersurface (extendP E F) →+* PlusI (hypersurface F) :=
  Ideal.Quotient.lift _ (splitMap F)
    (fun x h => (split_kernel F x).mpr (Ideal.mem_span_singleton.mp h))

lemma split_apply (p : Poly (PlusI E)) :
    splitCut F (cut (extendP E F) p)=splitMap F p := rfl

lemma split_inj : Function.Injective (splitCut F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change splitMap F p=0 → cut (extendP E F) p=0
  rw [cut_zero,split_kernel]
  exact id

lemma split_surj : Function.Surjective (splitCut F) := by
  intro z
  obtain ⟨x,a⟩ := Ideal.Quotient.mk_surjective z.re
  obtain ⟨y,b⟩ := Ideal.Quotient.mk_surjective z.im
  refine ⟨cut _ (extendP E x+extendP E y*C (j E)),?_⟩
  rw [split_apply,map_add,map_mul,split_real,split_real,split_j,
    show cut F x=z.re from a,show cut F y=z.im from b,pieces]

def splitEquiv : hypersurface (extendP E F) ≃+* PlusI (hypersurface F) :=
  RingEquiv.ofBijective (splitCut F) ⟨split_inj F,split_surj F⟩

theorem split_factorial (h : UniqueFactorizationMonoid (hypersurface (extendP E F))) :
    UniqueFactorizationMonoid (PlusI (hypersurface F)) :=
  (splitEquiv F).toMulEquiv.uniqueFactorizationMonoid h

#print axioms split_factorial
end
end Three.PlusI
