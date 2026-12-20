import LineConjugatesUnique

/-! Every automorphism of the finite extension over the shape field commutes with the derivation. -/
namespace Three.LineConjugates
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K R E : Type*} [Field K] [Field R] [Field E] [CharZero K] [CharZero E]
  {s x A B : E} {D T : E → E} {i : K →+* E} {j : FieldOf K →+* E}


variable [Algebra R E]

def Base (R : Type*) [Field R] [Algebra R E] (j : FieldOf K →+* E) :=
  ∀ y, y∈j.fieldRange ↔ y∈Set.range (algebraMap R E)

omit [CharZero K] [CharZero E] in
theorem Base.finite [FiniteDimensional R E] (b : Base R j) :
    FiniteDimensional j.fieldRange E := by
  let g : R →+* j.fieldRange :=
    (algebraMap R E).codRestrict j.fieldRange (fun a => (b _).mpr ⟨a,rfl⟩)
  let _ : Algebra R j.fieldRange := g.toAlgebra
  let _ : IsScalarTower R j.fieldRange E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite R j.fieldRange E

omit [CharZero K] [CharZero E] in
theorem Base.fixed (b : Base R j) (σ : E ≃ₐ[R] E) {x : E} (h : x∈j.fieldRange) :
    σ x=x := by
  obtain ⟨y,rfl⟩ := (b x).mp h
  exact σ.commutes y

omit [CharZero K] in
theorem commute [FiniteDimensional R E] (b : Base R j) (m : Param i s j)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0) (σ : E ≃ₐ[R] E) (x : E) :
    σ (D x)=D (σ x) := by
  let T := fun x => σ.symm (D (σ x))
  have u : Law T := by
    constructor
    · intro x y
      simp only [T,map_add,l.add]
    · intro x y
      simp only [T,map_mul,prodD l,map_add,AlgEquiv.symm_apply_apply,RingHom.id_apply]
  have v : D=T := by
    apply unique m b.finite l u
    · have g : σ s=s := b.fixed _ ⟨_,m.var⟩
      rw [show T s=σ.symm (D (σ s)) from rfl,g,d,map_one]
    intro c
    have g : σ (i c)=i c := b.fixed _ ⟨_,m.base c⟩
    rw [show T (i c)=σ.symm (D (σ (i c))) from rfl,g,f,map_zero]
  exact (congrArg σ (congrFun v x)).trans (σ.apply_symm_apply _)

end
end Three.LineConjugates
