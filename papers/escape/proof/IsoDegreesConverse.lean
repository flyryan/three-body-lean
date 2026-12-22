import IsoDegreesLengths

/-! All sides equal is precisely the exceptional branch. -/
namespace Three.IsoDegrees
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


open ZPlane

theorem Full.different (z : Full t S) : ¬Equal S := by
  intro e
  have v : (UV.U-UV.V : UV ℝ)=0 := by
    apply z
    intro r i
    rw [map_sub,read,UV.at_u,UV.at_v,e r i (Axial.left t) t,sub_self]
  have a := congrArg (UV.atPair (RingHom.id ℝ) 1 0) v
  rw [map_sub,map_zero,UV.at_u,UV.at_v,sub_zero] at a
  exact one_ne_zero a

variable (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0) (a : Match m t S)
include s p u n a

theorem criterion : algebraicRates S ↔ Equal S := by
  refine ⟨IsoSample.equal s p u n (Axial.choose.mpr ⟨t,a⟩),?_⟩
  exact fun g=>Classical.byContradiction fun b=>(lengths s p u n a b).different g

theorem independent_iff : Full t S ↔ ¬Equal S :=
  ⟨Full.different,fun k=>lengths s p u n a (mt (criterion s p u n a).mp k)⟩

theorem five_iff : (cartEquations S).height=(positionEquations S).height+5 ↔ ¬Equal S := by
  have o : m.isosceles S:=Axial.choose.mpr ⟨t,a⟩
  rw [middle_iff_extra s p u n,criterion s p u n a]
  exact and_iff_right (Shape.exists_extra s p u o.lengths)

end
end Three.IsoDegrees
