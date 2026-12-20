import OrbitCore

/-! The differential test for strict separation of two primes by constants
of a symmetry. This avoids a parameter count on orbit closures. -/
namespace Three.Symmetry
noncomputable section

variable {A : Type} [CommRing A] {P J : Ideal A} {D : A → A}

structure Test (D : A → A) (J : Ideal A) (E : Type) [Field E] where
  φ : A →+* E
  z : A → E
  law : Rule φ z
  ker (r) : φ r=0 ↔ r∈J
  kills (r) : r∈J → z r=0
  fixed (r) : D r=0 → z r=0

def Transverse (D : A → A) (J : Ideal A) :=
  ∀ {E : Type} [Field E] [CharZero E] (t : Test D J E), ∀ r, t.z r=0

lemma Test.zero {E : Type} [Field E] (t : Test D J E) {x} (h : t.φ x=0) :
    t.z x=0 := t.kills x ((t.ker x).mp h)
lemma Test.nonzero {E : Type} [Field E] (t : Test D J E) {x} (h : x∉P) (k : J≤P) :
    t.φ x≠0 := fun e => h (k ((t.ker x).mp e))

/-- A new equation not generated on the larger variety must already
be visible among the constants of the symmetry. -/
theorem separation {R : Type} [Field R] [CharZero R] (c : R →+* A)
    (d : Law D) (j : J.IsPrime) (sub : J<P) (k : Transverse D J) :
    ∃ x∈P, x∉J ∧ D x=0 := by
  classical
  let := j
  let B := A ⧸ J
  let E := FractionRing B
  let π := Ideal.Quotient.mk J
  let i := algebraMap B E
  let φ := i.comp π
  have inj : Function.Injective i := IsFractionRing.injective B E
  have ker (p) : φ p=0 ↔ p∈J := by
    rw [show φ p=i (π p) from rfl,map_eq_zero_iff i inj]
    exact Ideal.Quotient.eq_zero_iff_mem
  let : CharZero E := ⟨by
    intro m n e
    have g : (φ.comp c) (m:R)=(φ.comp c) (n:R) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=R) ((φ.comp c).injective g)⟩
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (J:Set A) ⊂ (P:Set A) from sub)
  have n : π x≠0 := fun e => nx (Ideal.Quotient.eq_zero_iff_mem.mp e)
  by_contra bad
  have dense : ∀ b∈d.ker.map π, π x∣b → b=0 := by
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    have m : a-x*r∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (a-x*r)=0
      rw [map_sub,map_mul,hb,sub_self])
    have v : a∈P := by simpa using P.add_mem (sub.le m) (P.mul_mem_right r hx)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra ne
    exact bad ⟨a,v,ne,ha⟩
  obtain ⟨Z,z,fix,detect⟩ := separate i inj (d.ker.map π) (π x) (π x) n (dvd_refl _) dense
  let t : Test D J E :=
    { φ := φ
      z := Z ∘ φ
      law := z.pre φ
      ker := ker
      kills := fun a ha => by rw [Function.comp_apply,(ker a).mpr ha,z.zero]
      fixed := fun a ha => fix _ ⟨a,ha,rfl⟩ }
  exact zero_ne_one ((k t x).symm.trans detect)

theorem strict {R : Type} [Field R] [CharZero R] (c : R →+* A)
    (d : Law D) (j : J.IsPrime) (sub : J<P) (k : Transverse D J) :
    core d J<core d P := by
  obtain ⟨a,h,n,v⟩ := separation c d j sub k
  exact lt_of_le_not_ge (core_mono d sub.le)
    (fun l => n (core_le d J (l (core_fixed d v h))))

#print axioms strict
end
end Three.Symmetry
