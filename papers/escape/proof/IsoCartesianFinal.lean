import IsoCartesianUnique

/-! A complete one-state criterion at every energy and angular momentum, including a changing choice of base. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


variable {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}

theorem unique (c : m.CartesianMotion I p v) (j : s∈I)
    (a : detected (arc I p v)) (n : ¬IsoEqual.test (p s,v s)) :
    ∃! t, pairs t (arc I p v) := by
  obtain ⟨t,e⟩:=(arc_iff c j).mp a
  refine ⟨t,(fixed_iff c j).mpr e,fun w b=>?_⟩
  exact not_ne_iff.mp fun l=>n (unambiguous (Trace.valid c _ (holds j)) l ((fixed_iff c j).mp b) e)

theorem decide (z : m.Valid r) :
    (∃ I p v,(0:ℝ)∈I ∧ (p 0,v 0)=r ∧ m.CartesianMotion I p v) ∧
    ∀ {I p v s},m.CartesianMotion I p v → s∈I → (p s,v s)=r →
      let S:=arc I p v
      (∀ t, pairs t S ↔ test m t r) ∧
      (detected S ↔ ∃ t,test m t r) ∧
      (detected S → ¬IsoEqual.test r → ∃! t,pairs t S) := by
  obtain ⟨I,p,v,n,b,e,c⟩:=m.local_existence z
  refine ⟨⟨I,p,v,n,Prod.ext b e,c⟩,?_⟩
  rintro J P V u a j rfl
  exact ⟨fun _=>fixed_iff a j,arc_iff a j,unique a j⟩

end
end Three.IsoCartesian
