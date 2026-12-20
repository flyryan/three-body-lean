import SphereCrossing

/-! The real position comparison at zero angular momentum includes every lineup of a preserved comparison set. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}


lemma triangle_required (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (k : (cartEquations S).height=(positionEquations S).height+4) :
    ∃ r∈S, area r≠0 := by
  by_contra! a
  rcases Collinear.dichotomy s p u a with ⟨_,e,_⟩|⟨_,g,_⟩
  · have v := Ideal.height_ne_top (Tilt.pos_prime s p).ne_top
    have j := (ENat.add_le_add_iff_left v).mp (e.ge.trans k.le)
    norm_num at j
  exact Sphere.active s p k g

lemma present (y : Place.positions C ⊆ Place.positions S) (i : r∈C) :
    ∃ v : Triple, (r.1,v)∈S := by
  obtain ⟨⟨q,w⟩,j,e⟩ := y (Set.mem_image_of_mem Prod.fst i)
  change q=r.1 at e
  exact ⟨w,e ▸ j⟩

theorem zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h 0) (l : m.Persists C) :
    C ⊆ S ↔ Place.positions C ⊆ Place.positions S := by
  refine ⟨fun i => Set.image_mono i,fun y => ?_⟩
  have b (r) (j : r∈C) (n : area r≠0) : r∈S := by
    obtain ⟨w,i⟩ := present y j
    exact all_at_triangle s p c k i n (v j)
  intro r j
  by_cases n : area r=0
  · by_cases g : normalRate m r=0
    · obtain ⟨w,i⟩ := present y j
      exact substitute s p c a k i (v j) (Or.inr ⟨rfl,fixedLine (v j) n g⟩)
    exact crossing s c v l b j n g
  exact b r j n

end
end Three.Sphere
