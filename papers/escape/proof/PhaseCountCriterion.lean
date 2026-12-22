import PhaseCountEqual

/-! The exact height criterion uses equality of two lengths without assuming symmetry of the masses. -/
namespace Three.PhaseCount
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


def Repeated (S : Set Snapshot) := ∃ t, IsoCartesian.pairs t S

variable (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0)
include s p u n

theorem exact_fifth :
    (cartEquations S).height=(positionEquations S).height+5 ↔
      m.isosceles S ∧ ¬IsoSample.Equal S := by
  constructor
  · intro k
    obtain ⟨j,b⟩:=(VelocityGap.detect s p u n).mp k
    exact ⟨j,fun a=>b (equal_rates s p u n a)⟩
  exact fun ⟨j,q⟩=>(PhaseActual.free s p u n j q).1

omit n in
theorem symmetry (a : Repeated S) (b : ¬IsoSample.Equal S) :
    m.isosceles S := by
  obtain ⟨t,w⟩:=a
  have h:=(IsoCartesian.family s p u w).resolve_left b
  exact Axial.choose.mpr ⟨t,h.1,w,Data.equal_rates s u w⟩

theorem repeated_iff :
    (cartEquations S).height=(positionEquations S).height+5 ↔
      Repeated S ∧ ¬IsoSample.Equal S := by
  rw [exact_fifth s p u n]
  constructor
  · rintro ⟨j,b⟩
    obtain ⟨t,a⟩:=Axial.choose.mp j
    exact ⟨⟨t,a.dist⟩,b⟩
  exact fun ⟨a,b⟩=>⟨symmetry s p u a b,b⟩

end
end Three.PhaseCount
