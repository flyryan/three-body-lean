import JointGap

/-! A derivative test on a parametrized branch.  No smoothness assumption
is needed.  In particular it applies using a generic evaluation in an
ultrapower of the reals. -/
namespace Three
noncomputable section
variable {A C E : Type} [CommRing A] [CommRing C] [Field E]
  {f : C →+* A} {R : Set A} {φ : A →+* E}

/-- Once the parameters and defining equations are fixed, no tangent
direction remains at the generic point or at any generalization. -/
def Controls (f : C →+* A) (R : Set A) (φ : A →+* E) :=
  ∀ {F : Type} [Field F] [CharZero F] {j : A →+* F} {Z : A → F}, Rule j Z →
    RingHom.ker j ≤ RingHom.ker φ → (∀ c, Z (f c)=0) →
    (∀ r∈R, Z r=0) → ∀ a, Z a=0

lemma Controls.minimal (c : ℝ →+* A) (u : Controls f R φ)
    (i : Function.Injective (φ.comp f)) (v : ∀ r∈R, φ r=0) :
    RingHom.ker φ ∈ (Ideal.span R).minimalPrimes := by
  classical
  refine ⟨⟨RingHom.ker_isPrime _,Ideal.span_le.mpr (fun r h => v r h)⟩,?_⟩
  intro Q h le
  by_contra bad
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (Q:Set A) ⊂ (RingHom.ker φ:Set A)
    from lt_of_le_not_ge le bad)
  let := h.1
  let B := A ⧸ Q
  let F := FractionRing B
  let π := Ideal.Quotient.mk Q
  let α := algebraMap B F
  let j := α.comp π
  have ia : Function.Injective α := IsFractionRing.injective B F
  let : CharZero F := charZero_into (j.comp c)
  have k (a) : j a=0 ↔ a∈Q := by
    rw [show j a=α (π a) from rfl,map_eq_zero_iff α ia]
    exact Ideal.Quotient.eq_zero_iff_mem
  have nz : π x ≠ 0 := fun e => nx (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have fr : ∀ b∈(π.comp f).range, π x∣b → b=0 := by
    rintro _ ⟨a,rfl⟩ ⟨b,w⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    change π (f a)=π x*π r at w
    have m : f a-x*r∈Q := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (f a-x*r)=0
      rw [map_sub,map_mul,w,sub_self])
    have va : φ (f a)=0 := by
      apply RingHom.mem_ker.mp
      simpa using (RingHom.ker φ).add_mem (le m) ((RingHom.ker φ).mul_mem_right r hx)
    rw [(map_eq_zero_iff (φ.comp f) i).mp va,map_zero]
  obtain ⟨Z,d,z,e⟩ := separate α ia _ (π x) (π x) nz (dvd_refl _) fr
  have q := u (j:=j) (d.pre j) (fun a w => le ((k a).mp w))
    (fun a => z _ ⟨a,rfl⟩) (fun r hr => by
      change Z (j r)=0
      rw [(k r).mpr (h.2 (Ideal.subset_span hr)),d.zero]) x
  exact zero_ne_one (q.symm.trans e)

lemma Controls.preserves [CharZero E] (u : Controls f R φ)
    (i : Function.Injective (φ.comp f)) (v : ∀ r∈R, φ r=0)
    {X : A → A} (d : Law X) (t : ∀ r∈R, φ (X r)=0) :
    Maintains X (RingHom.ker φ) := by
  have w : Rule (φ.comp f) ((φ ∘ X) ∘ f) := (d.post φ).pre f
  obtain ⟨U,b,l⟩ := (descend w (fun a h => by
    rw [(map_eq_zero_iff _ i).mp h,w.zero])).total
  have y : Rule φ (φ ∘ X) := d.post φ
  have z : Rule φ (U ∘ φ) := b.pre φ
  have e := u (y.minus z) le_rfl
    (fun a => sub_eq_zero.mpr (l _ _ ⟨a,rfl,rfl⟩).symm) (fun r h => by
       simp only [Function.comp_apply,t r h,v r h,b.zero,sub_self])
  intro a ha
  change φ a=0 at ha
  change φ (X a)=0
  exact (sub_eq_zero.mp (e a)).trans (by rw [Function.comp_apply,ha,b.zero])

#print axioms Controls.minimal
#print axioms Controls.preserves
end
end Three
