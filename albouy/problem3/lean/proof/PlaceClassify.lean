import PlaceFinite

/-! Classifying mirror families by finite equations on the directions. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}


theorem canonical (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (u : m.Persists S) (n : ¬algebraicRates S) (l : Match m t S) :
    Directions m h t S (admits t S) := by
  obtain ⟨U,k,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h 0 S (germAt U) := ⟨s,k⟩
  exact ⟨fun _ _ i x => cone w (Stretch.axes b s l) u n i x,
    fun _ => exact_test w l b u n c⟩

theorem Directions.sufficient (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (a : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Directions m h t S J) : m.Persists S ∧
      (cartEquations S).height=(positionEquations S).height+5 := by
  have l := d.symmetry a
  have y := Axial.choose.mpr ⟨t,l⟩
  have n := d.free s p l b
  have u := Axial.converse s p c b n y (d.tangent s l)
  exact ⟨u,(middle_iff_extra s p u b).mpr ⟨Shape.exists_extra s p u y.lengths,n⟩⟩

theorem classify (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0) :
    (m.Persists S ∧ (cartEquations S).height=(positionEquations S).height+5) ↔
      Description m h S := by
  constructor
  · rintro ⟨u,k⟩
    obtain ⟨t,l⟩ := Axial.choose.mp (middle_isosceles s p u b k)
    obtain ⟨j,f,o⟩ := Place.finite t S
    refine ⟨t,l.mass,j,f,?_⟩
    rw [←o]
    exact canonical s p c b u (middle_extra s p u k).2 l
  rintro ⟨t,l,_,_,d⟩
  exact d.sufficient s p c b l

end
end Three.Place
