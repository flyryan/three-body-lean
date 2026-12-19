module

public import Four.Place
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Expose a pole by a valuation trivial on a given field of constants.
We work in a larger algebraically closed field so all required roots
and coefficient representatives are available. -/
@[expose] public section
noncomputable section
namespace Axis
open Polynomial
variable {E : Type} [Field E] {U : ValuationSubring E} {B : Subfield E}

theorem integral_iff (x : E) :
    IsIntegral B x ↔ ∀ W : ValuationSubring E, B.toSubring ≤ W.toSubring → x ∈ W := by
  have e := iInf_valuationSubring_superset (K:=E) (s:=(B.toSubring : Set E))
  rw [Subring.closure_eq] at e
  change x ∈ (integralClosure B.toSubring E).toSubring ↔ _
  rw [←e,Subring.mem_iInf]
  exact ⟨fun h W t => h ⟨W,t⟩,fun h W => h _ W.property⟩

def Coeff (U : ValuationSubring E) (B : Subfield E) : Prop :=
  Maximal (fun B : Subfield E => B.toSubring ≤ U.toSubring) B

theorem enlarge (h : B.toSubring ≤ U.toSubring) : ∃ C, B ≤ C ∧ Coeff U C := by
  let S : Set (Subfield E) := {A | A.toSubring ≤ U.toSubring}
  apply zorn_le_nonempty₀ S _ B h
  intro c sub ordered y hy
  refine ⟨sSup c,?_,fun _ hz => le_sSup hz⟩
  intro x hx
  obtain ⟨A,i,j⟩ := (Subfield.mem_sSup_of_directedOn ⟨y,hy⟩ ordered.directedOn).mp hx
  exact (show A.toSubring ≤ U.toSubring from sub i) j

namespace Coeff
variable (h : Coeff U B)
include h

theorem in_ring {x : E} (a : x ∈ B) : x ∈ U := h.1 a

theorem alg {x : E} (a : IsAlgebraic B x) : x ∈ B := by
  have k : B ≤ (algebraicClosure B E).toSubfield :=
    fun y hy => (algebraicClosure B E).algebraMap_mem ⟨y,hy⟩
  have s : (algebraicClosure B E).toSubfield.toSubring ≤ U.toSubring := by
    intro y hy
    have r : IsAlgebraic B y := mem_algebraicClosure_iff.mp hy
    exact (integral_iff _).mp r.isIntegral U h.1
  exact (h.2 s k) (mem_algebraicClosure_iff.mpr a)

theorem closed [IsAlgClosed E] : IsAlgClosed B := by
  apply IsAlgClosed.of_exists_root
  intro p m i
  obtain ⟨x,g⟩ := IsAlgClosed.exists_aeval_eq_zero E p
    (fun e => i.natDegree_pos.ne' (by simp [Polynomial.natDegree,e]))
  have k : x ∈ B := h.alg ⟨p,m.ne_zero,g⟩
  refine ⟨⟨x,k⟩,?_⟩
  apply (algebraMap B E).injective
  rw [map_zero,←eval₂_hom]
  exact g

end Coeff
end Axis
