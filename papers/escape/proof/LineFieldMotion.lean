import LineFieldBasic

/-! The two formal derivatives preserve the local ring at each finite prime. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E}


variable (t : Chart φ D Z δ)
include t

omit [CharZero K] [CharZero E] in
lemma Chart.stableD (a : Prime p) : Stable (atPrime φ a) D :=
  Locus.stable t.inj a t.dx (fun q => by rw [t.var];exact image _ _ _)

omit [CharZero K] [CharZero E] in
lemma Chart.stableZ (a : Prime p) : Stable (atPrime φ a) Z :=
  Locus.stable t.inj a t.dy (fun q => by rw [t.par];exact image _ _ _)

omit [CharZero K] [CharZero E] in
lemma Chart.value (k : K) : D (φ (C k)) = 0 ∧ Z (φ (C k)) = φ (C (δ k)) := by
  rw [t.var,t.par,derivative_C,map_zero,byCoeff_C]
  exact ⟨rfl,rfl⟩

omit [CharZero K] [CharZero E] in
lemma Chart.variable : D (φ X) = 1 ∧ Z (φ X) = 0 := by
  rw [t.var,t.par,derivative_X,map_one,byCoeff_X,map_zero]
  exact ⟨rfl,rfl⟩

theorem Chart.no_simple (a : Prime p) (e : D x = y) (b : φ p * y ∈ atPrime φ a) :
    y ∈ atPrime φ a := by
  have l := local_at t.toParameter a
  have s : D (φ p) ≠ 0 := by rw [t.var];exact nz t.inj (transverse a)
  have v : (D (φ p))⁻¹ ∈ atPrime φ a := by rw [t.var];exact inverse t.inj a (transverse a)
  exact Locus.residue t.dx (t.stableD a) l.reg l.ints s v (l.clear x)
    (atPrime φ a).zero_mem b (by rw [e,zero_mul,add_zero])

end
end Three.LineField
