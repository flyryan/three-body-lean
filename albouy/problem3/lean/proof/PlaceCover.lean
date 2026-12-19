import PlaceFollow

/-! On the same joint level every preserved set over these positions is already contained in the mirror family. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop} {C : Set Snapshot}


def positions (S : Set Snapshot) : Set Triple := Prod.fst '' S

theorem maximal (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (b : ∃ r∈S, area r≠0)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+5)
    (v : C ⊆ m.shell h 0) (l : m.Persists C) :
    C ⊆ S ↔ positions C ⊆ positions S := by
  refine ⟨fun i => Set.image_mono i,?_⟩
  intro y
  obtain ⟨t,a⟩ := Axial.choose.mp (middle_isosceles s p u b k)
  have d := canonical s p c b u (middle_extra s p u k).2 a
  have cover (r) (i : r∈C) : Position m h t (admits t S) r.1 := by
    apply (d.project _).mp
    obtain ⟨⟨q,w⟩,j,o⟩ := y (Set.mem_image_of_mem Prod.fst i)
    change q=r.1 at o
    exact ⟨w,o ▸ j⟩
  have e (r) (i : r∈C) := (cover r i).arms
  have z : Match m t C := ⟨a.mass,e,equal_rates v l e⟩
  intro r j
  exact (d.test _).mpr ⟨(v j).1,(v j).2.1,e r j,z.axes v j false,z.axes v j true,
    (z.orthogonal v j).2.2.1,(cover _ j).altitude,follow v l z d (fun _ i => (cover _ i).altitude) j⟩

end
end Three.Place
