import BoundaryCostFinal

/-! One auxiliary real variable records the scaled distance from a moving center. -/
namespace Three.BoundaryLift
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint 
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


abbrev Aux (ι R : Type) [CommRing R] := MvPolynomial (Option ι) (Polynomial (Polynomial R))

def lift (f : MvPolynomial ι R) : Aux ι R :=
  rename some (MvPolynomial.map Polynomial.C (MvPolynomial.map Polynomial.C f))

def equation (f z : MvPolynomial ι R) : Aux ι R :=
  lift f ^ 2 + (X none - C (Polynomial.X : Polynomial (Polynomial R)) * (lift z - C (Polynomial.C (Polynomial.X : Polynomial R))))^2

def augment (x : ι → ℝ) (t : ℝ) : Option ι → ℝ
  | none => t
  | some i => x i

def restrict (y : Option ι → ℝ) : ι → ℝ := y ∘ some

variable (φ : R →+* ℝ) (c L : ℝ) (y : Option ι → ℝ)
omit [Fintype ι] in
lemma lifted (f : MvPolynomial ι R) :
    eval₂Hom (read (read φ c) L) y (lift f)=eval₂Hom φ (restrict y) f := by
  rw [lift,eval₂Hom_rename,constant_lift,constant_lift]
  rfl

omit [Fintype ι] in
lemma zero (f z : MvPolynomial ι R) :
    eval₂Hom (read (read φ c) L) y (equation f z)=0 ↔
    eval₂Hom φ (restrict y) f=0 ∧ y none=L*(eval₂Hom φ (restrict y) z-c) := by
  simp only [equation,map_add,map_pow,map_sub,map_mul,lifted,eval₂Hom_C,
    eval₂Hom_X',read_X,read_C]
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
    sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero]

lemma cost_split (d : ℕ) :
    weight d y=(y none)^(2*d)+weight d (restrict y) := by
  simp [weight,Fintype.sum_option,restrict]

end
end Three.BoundaryLift
