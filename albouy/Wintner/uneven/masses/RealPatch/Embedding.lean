module

public import RealPatch.Bracket
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

open Polynomial IntermediateField AlgebraicIndependent
variable {α ι : Type} {l : Ultrafilter α} {x : ι → Pool l}

/-- Extend a suitable embedding of the rational function field over
any finite subextension inside the field of germs. -/
theorem finite_extension [Finite ι] (h : AlgebraicIndependent ℚ x)
    (E : IntermediateField (Base x) (Pool l)) [FiniteDimensional (Base x) E] :
    Nonempty (E →+* ℝ) := by
  let b:=Field.powerBasisOfFiniteOfSeparable (Base x) E
  let P:=minpoly (Base x) b.gen
  have s : P.Separable := (minpoly.irreducible b.isIntegral_gen).separable
  have r : P.eval₂ (Base x).val.toRingHom (E.val b.gen)=0 := by
    change aeval (E.val b.gen) (minpoly (Base x) b.gen)=0
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨φ,t,z⟩:=specialize h P r (s.eval₂_derivative_ne_zero _ r)
  let _ : Algebra (Base x) ℝ := φ.toAlgebra
  exact ⟨(b.lift t z).toRingHom⟩

/-- Every finite collection of real germs along an ultrafilter lies in
a subfield with a real embedding. The embedding need not preserve order. -/
theorem small {S : Set (Pool l)} (hf : S.Finite) :
    ∃ E : Subfield (Pool l), S ⊆ E ∧ Nonempty (E →+* ℝ) := by
  classical
  let M := matroid ℚ (Pool l)
  obtain ⟨T,b⟩:=M.exists_isBasis S (by simp [M,matroid_e])
  let x : T → Pool l := Subtype.val
  have h : AlgebraicIndependent ℚ x:=matroid_indep_iff.mp b.indep
  have c:=b.subset_closure
  rw [show M=matroid ℚ (Pool l) from rfl,matroid_closure_eq] at c
  have k : ∀ r∈S,IsIntegral (Base x) r := by
    intro r hr
    apply IsAlgebraic.isIntegral
    unfold Base
    rw [show range x=T from Subtype.range_coe]
    exact isAlgebraic_adjoin_iff.mpr ((Subalgebra.mem_algebraicClosure ..).mp (c hr))
  let E:=adjoin (Base x) S
  have : Finite T := (hf.subset b.subset).to_subtype
  have : Finite S := hf.to_subtype
  have : FiniteDimensional (Base x) E := finiteDimensional_adjoin k
  exact ⟨E.toSubfield,fun _ hr=>subset_adjoin _ _ hr,finite_extension h E⟩

end RealPatch
