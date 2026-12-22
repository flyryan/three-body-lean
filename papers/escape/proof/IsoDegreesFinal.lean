import IsoDegreesConverse

/-! The complete zero-spin velocity alternative under an additional position relation. -/
namespace Three.IsoDegrees
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S,area r≠0)
include s p u n

theorem two_cases (a : Match m t S) :
    (Equal S ∧ (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S) ∨
    (Full t S ∧ (cartEquations S).height=(positionEquations S).height+5 ∧
      oneFreeRate S ∧ Stretch.Scales t S) := by
  by_cases e : Equal S
  · have g := (criterion s p u n a).mpr e
    exact Or.inl ⟨e,(rates_iff p).mpr g,g,rates_finite s p g⟩
  have k := (five_iff s p u n a).mpr e
  exact Or.inr ⟨(independent_iff s p u n a).mpr e,k,middle_case s p k,
    (Stretch.axes n s a).scales s p u (mt (criterion s p u n a).mp e)⟩

theorem exact_fifth :
    (cartEquations S).height=(positionEquations S).height+5 ↔
      m.isosceles S ∧ ¬Equal S := by
  constructor
  · intro k
    have a:=middle_isosceles s p u n k
    obtain ⟨t,b⟩:=Axial.choose.mp a
    exact ⟨a,(five_iff s p u n b).mp k⟩
  rintro ⟨a,b⟩
  obtain ⟨t,j⟩:=Axial.choose.mp a
  exact (five_iff s p u n j).mpr b

theorem finite_iff (g : Shape.extra m h 0 S) :
    algebraicRates S ↔ (m.isosceles S → Equal S) := by
  constructor
  · exact fun a i=>IsoSample.equal s p u n i a
  intro i
  by_contra z
  have b:=isosceles_of_extra s p u n g z
  obtain ⟨t,l⟩:=Axial.choose.mp b
  exact z ((criterion s p u n l).mpr (i b))

end
end Three.IsoDegrees
