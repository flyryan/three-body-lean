import LineTripleData

/-! Partial derivatives of the three pole terms -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


omit [CharZero K] [CharZero E] in
lemma Ray.nz (A : Ray K) (i : Function.Injective φ) (z : K) : A.u φ z ≠ 0 :=
  (map_ne_zero_iff _ i).mpr (X_sub_C_ne_zero _)

variable (t : LineField.Chart φ D Z δ)
include t

omit [CharZero K] [CharZero E] in
lemma du (l : A.Fixed δ) (v : δ z = 1) :
    D (A.u φ z) = 1 ∧ Z (A.u φ z) = -φ (C A.a) := by
  rw [Ray.u,map_sub,t.dx.sub,t.dy.sub,(t.value _).1,(t.value _).2,
      t.variable.1,t.variable.2,prodD t.dz,l.da,v,mul_one,zero_mul,zero_add,
      sub_zero,zero_sub]
  exact ⟨rfl,rfl⟩

omit [CharZero K] [CharZero E] in
lemma split (l : A.Fixed δ) (v : δ z = 1) :
    D (A.part φ z) = -(φ (C A.r)*(A.u φ z)⁻¹^2) ∧
    Z (A.part φ z) = φ (C A.a)*φ (C A.r)*(A.u φ z)⁻¹^2 := by
  unfold Ray.part
  rw [prodD t.dx,prodD t.dy,(t.value _).1,(t.value _).2,l.dr,map_zero,map_zero,
    LineResidue.inv t.dx (A.nz t.inj z),LineResidue.inv t.dy (A.nz t.inj z),
    (du t l v).1,(du t l v).2]
  constructor <;> ring

omit [CharZero K] [CharZero E] in
lemma paired (l : A.Fixed δ) (v : δ z = 1) :
    D (A.link φ z) = -Z (A.part φ z) ∧
    Z (A.link φ z) = φ (C A.a)^2*φ (C A.r)*(A.u φ z)⁻¹^2 := by
  unfold Ray.link
  rw [prodD t.dx,prodD t.dy,(t.value _).1,(t.value _).2,l.da,map_zero,map_zero,
    (split t l v).1,(split t l v).2]
  constructor <;> ring

end
end Three.LineTriple
