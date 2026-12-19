import PlaceCover

/-! Real positions determine the family. For arbitrary initial directions one finite list tests both positions and velocities. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop} {C : Set Snapshot}


theorem reconstruct (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5) :
    ∃ t, Match m t S ∧ Directions m h t S (admits t S) ∧
      (∀ q, q∈positions S ↔ Position m h t (admits t S) q) ∧
      ∃ (n : ℕ) (f : Fin n → R), admits t S=tests f := by
  obtain ⟨t,a⟩ := Axial.choose.mp (middle_isosceles s p u b k)
  have d := canonical s p c b u (middle_extra s p u k).2 a
  refine ⟨t,a,d,?_,Place.finite t S⟩
  intro q
  rw [←d.project q]
  constructor
  · rintro ⟨⟨g,v⟩,l,rfl⟩
    exact ⟨v,l⟩
  rintro ⟨v,l⟩
  exact ⟨(q,v),l,rfl⟩

theorem rigidity (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5)
    (v : C ⊆ m.shell h 0) (j : (cartEquations C).IsPrime)
    (e : m.algebraicOnEnergy h C) (l : m.Persists C)
    (w : (cartEquations C).height=(positionEquations C).height+5) :
    S=C ↔ positions S=positions C := by
  refine ⟨fun i => congrArg positions i,fun i => ?_⟩
  have g : ∃ r∈C, area r≠0 := by
    obtain ⟨r,o,x⟩ := b
    obtain ⟨y,f,h⟩ := i.le (show r.1∈positions S from ⟨r,o,rfl⟩)
    refine ⟨y,f,?_⟩
    rw [area,h]
    exact x
  exact Set.Subset.antisymm ((maximal v j e g l w s u).mpr i.le)
    ((maximal s p c b u k v l).mpr i.ge)

end
end Three.Place
