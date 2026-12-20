import FamilyFinal

/-! A differential test on the fraction field of the larger family.
The derivative here is algebraic and need not be the vector field of a motion. -/
namespace Three.Symmetry.Gram
noncomputable section
variable {A : Type} [CommRing A] {P J : Ideal A} {S : Subring A}

def Enough (S : Subring A) (J : Ideal A) :=
  ∀ {E : Type} [Field E] [CharZero E] (φ : A →+* E) (Z : E → E), Law Z →
    (∀ x, φ x=0 ↔ x∈J) → (∀ x∈S, Z (φ x)=0) → ∀ x, Z (φ x)=0

theorem detect (c : ℝ →+* A) (j : J.IsPrime) (sub : J<P)
    (a : Agrees S P J) (k : Enough S J) : False := by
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
    have g : (φ.comp c) (m:ℝ)=(φ.comp c) (n:ℝ) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=ℝ) ((φ.comp c).injective g)⟩
  obtain ⟨x,hx,nx⟩ := Set.exists_of_ssubset (show (J:Set A) ⊂ (P:Set A) from sub)
  have n : π x≠0 := fun e => nx (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have dense : ∀ b∈S.map π, π x∣b → b=0 := by
    rintro _ ⟨y,ha,rfl⟩ ⟨b,hb⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    have m : y-x*r∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change π (y-x*r)=0
      rw [map_sub,map_mul,hb,sub_self])
    have v : y∈P := by simpa using P.add_mem (sub.le m) (P.mul_mem_right r hx)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact a _ ha v
  obtain ⟨Z,z,fix,detect⟩ := separate i inj (S.map π) (π x) (π x) n (dvd_refl _) dense
  exact zero_ne_one ((k φ Z z ker (fun a ha => fix _ ⟨a,ha,rfl⟩) x).symm.trans detect)

#print axioms detect
end
end Three.Symmetry.Gram
