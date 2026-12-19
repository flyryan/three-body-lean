import NormDivisor

/-! Derivations on the quotient and the exact divisor hypothesis
needed by norm descent. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R A : Type} [CommRing R] [CommRing A] {D : R → R}

structure Projected (f : R →+* A) (D : R → R) (X : A → A) : Prop where
  law : Law X
  agree (r) : X (f r)=f (D r)

lemma project_law (d : Law D) (f : R →+* A) (s : Function.Surjective f)
    (u : ∀ x, f x=0 → f (D x)=0) : ∃ X, Projected f D X := by
  let g := Function.surjInv s
  have k (x) : f (g x)=x := Function.surjInv_eq s x
  let X := fun a => f (D (g a))
  have e (r) : X (f r)=f (D r) := by
    have y := u (g (f r)-r) (by rw [map_sub,k,sub_self])
    rwa [d.sub,map_sub,sub_eq_zero] at y
  refine ⟨X,⟨?_,?_⟩,e⟩
  · intro x y
    obtain ⟨a,rfl⟩ := s x
    obtain ⟨b,rfl⟩ := s y
    rw [←map_add,e,e,e,d.add,map_add]
  · intro x y
    obtain ⟨a,rfl⟩ := s x
    obtain ⟨b,rfl⟩ := s y
    rw [←map_mul,e,e,e,prodD d,map_add,map_mul,map_mul];rfl

lemma Projected.stable {f : R →+* A} {X : A → A} (k : Projected f D X)
    (s : Function.Surjective f) {P : Ideal R} (u : Maintains D P) :
    Maintains X (Ideal.map f P) := by
  intro x h
  obtain ⟨y,t,rfl⟩ := (Ideal.mem_map_iff_of_surjective f s).mp h
  rw [k.agree]
  exact Ideal.mem_map_of_mem _ (u _ t)

variable {E : Type} [Field E] {F : Poly E} {P : Ideal (Poly E)}
    {Y : Poly E → Poly E}

lemma cut_onto (F : Poly E) : Function.Surjective (cut F) := Ideal.Quotient.mk_surjective

lemma project_cut (d : Law Y) (t : F∣Y F) :
    ∃ X, Projected (cut F) Y X := by
  apply project_law d _ (cut_onto F)
  intro f h
  obtain ⟨y,rfl⟩ := cut_zero.mp h
  rw [prodD d,map_add,map_mul,map_mul,cut_zero.mpr t,cut_self,zero_mul,zero_mul,add_zero]

lemma cut_mem (a : F∈P) {p : Poly E} :
    cut F p∈Ideal.map (cut F) P ↔ p∈P := by
  refine ⟨?_,Ideal.mem_map_of_mem _⟩
  intro h
  obtain ⟨y,t,e⟩ := (Ideal.mem_map_iff_of_surjective _ (cut_onto F)).mp h
  have b : y-p∈P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr a) (Ideal.Quotient.eq.mp e)
  simpa using P.sub_mem t b

lemma cut_divisor (t : Prime F) (p : P.IsPrime) (h : P.height=2)
    (a : F∈P) : Divisor (Ideal.map (cut F) P) := by
  let B := Ideal.span {F}
  have r : B.IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have l : B≤P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr a)
  have z : RingHom.ker (cut F)≤P := fun x b => l (Ideal.Quotient.eq_zero_iff_mem.mp b)
  refine ⟨Ideal.map_isPrime_of_surjective (cut_onto F) z,?_,?_⟩
  · by_contra! no
    have e : P=B := le_antisymm
      (fun _ m => Ideal.Quotient.eq_zero_iff_mem.mp (no _ (Ideal.mem_map_of_mem _ m))) l
    have d := Ideal.height_span_singleton_le_one t.not_isUnit
    rw [e] at h
    exact (show ¬(2:ℕ∞)≤1 by norm_num) (h ▸ d)
  · rintro J j ⟨x,hx,nx⟩ v
    have u : (J.comap (cut F)).IsPrime := Ideal.comap_isPrime _ _
    have w : B<J.comap (cut F) := by
      apply lt_of_le_not_ge
      · apply Ideal.span_le.mpr
        apply Set.singleton_subset_iff.mpr
        change cut F F∈J
        rw [cut_self];exact J.zero_mem
      · intro o
        obtain ⟨b,rfl⟩ := cut_onto F x
        exact nx (Ideal.Quotient.eq_zero_iff_mem.mpr (o hx))
    have le : J.comap (cut F)≤P := fun _ i => (cut_mem a).mp (v i)
    apply Ideal.map_le_iff_le_comap.mpr
    by_contra bad
    have c : (⊥:Ideal (Poly E))<B :=
      bot_lt_iff_ne_bot.mpr (fun y => t.ne_zero (Ideal.mem_bot.mp
        (show F∈(⊥:Ideal (Poly E)) from y ▸ (show F∈B from Ideal.subset_span (Set.mem_singleton _)))))
    have b := (add_le_add_left (Ideal.height_add_one_le_of_lt_of_isPrime c) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime w)
    have d := (add_le_add_left b 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge le bad))
    rw [h,Ideal.height_bot] at d
    norm_num at d

theorem cut_darboux [CharZero E] (t : Prime F)
    (u : UniqueFactorizationMonoid (PlusI (hypersurface F)))
    (p : P.IsPrime) (h : P.height=2) (a : F∈P)
    (d : Law Y) (k : F∣Y F) (v : Maintains Y P) :
    ∃ f∈P, ¬F∣f ∧ ∃ b, F∣Y f-b*f := by
  have r : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have i : IsDomain (PlusI (hypersurface F)) := IsDomain.mk
  have two : IsUnit (2:hypersurface F) := by
    have y := (isUnit_iff_ne_zero.mpr (two_ne_zero (α:=E))).map ((cut F).comp C)
    rwa [map_ofNat] at y
  obtain ⟨X,x⟩ := project_cut d k
  obtain ⟨q,j,n,y⟩ := PlusI.darboux (cut_divisor t p h a)
    x.law (x.stable (cut_onto F) v) two
  obtain ⟨f,rfl⟩ := cut_onto F q
  obtain ⟨b,tb⟩ := y
  obtain ⟨g,rfl⟩ := cut_onto F b
  refine ⟨f,(cut_mem a).mp j,fun z => n (cut_zero.mpr z),g,cut_zero.mp ?_⟩
  rw [map_sub,map_mul,←x.agree,mul_comm,sub_eq_zero]
  exact tb

#print axioms cut_darboux
end
end Three
