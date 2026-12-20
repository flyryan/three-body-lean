import FamilyCanonical

/-! A six-equation parent has unrestricted directions and no
further symmetry requirement. All of these hypotheses use just
the ordinary physical level and real polynomial equations. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction Symmetry
variable {m : Data} {S T : Set Snapshot} {h : ℝ} {r : Snapshot} {e : ℕ∞}

def parent (m : Data) (h : ℝ) (S T : Set Snapshot) :=
  S ⊆ T ∧ T ⊆ m.shell h 0 ∧ m.algebraicOnEnergy h T ∧ m.Persists T ∧
    (cartEquations T).IsPrime ∧ (cartEquations T).height=6 ∧ ¬planeRelation T

lemma parent.of_enlargement (E : Enlargement m h S T e) (w : e≠⊤)
    (k : (cartEquations S).height=6+e) : parent m h S T :=
  ⟨E.contains,E.family.level,E.algebraic,E.family.motion,E.family.prime,E.at_six w k,E.free⟩

lemma parent.enlarge (b : parent m h S T) (k : (cartEquations S).height=6+e) :
    Enlargement m h S T e := by
  obtain ⟨i,s,c,u,p,t,z⟩ := b
  exact ⟨i,⟨s,p,six_triangle s p t.le u,u⟩,c,z,by rwa [t]⟩

lemma parent.rotates (b : parent m h S T) : rotations m T := by
  obtain ⟨_,s,_,u,p,t,z⟩ := b
  exact low_rotation ⟨s,p,six_triangle s p t.le u,u⟩ z t

lemma parent.axis (b : parent m h S T) (n : V ℝ) : axial m T n := by
  obtain ⟨ω,y,v⟩ := perpendicular n
  obtain ⟨D,a⟩ := m.spin ω
  exact ⟨ω,y,v,D,a,b.rotates ω D a⟩

lemma parent.unique (E : Enlargement m h S T e) (g : greatest m S T) (w : e≠⊤)
    (k : (cartEquations S).height=6+e) : ∃! U, parent m h S U :=
  ⟨T,parent.of_enlargement E w k,fun _ j => (g.six E w k (j.enlarge k)).symm⟩

theorem parent.counts (b : parent m h S T) :
    ((positionEquations T).height=0 ∧ algebraicRates T ∧ finiteRates T) ∨
    ((positionEquations T).height=1 ∧ oneFreeRate T) := by
  obtain ⟨_,s,_,u,p,t,z⟩ := b
  have v := ((six_classification s p t u).resolve_left (fun a => z (one_relation a.1))).2.1
  by_cases k : (positionEquations T).height=0
  · have a := (rates_iff p).mp (by rw [t,k,zero_add])
    exact Or.inl ⟨k,a,rates_finite s p a⟩
  have j := le_antisymm v (Order.one_le_iff_ne_zero.mpr k)
  exact Or.inr ⟨j,middle_case s p (by rw [t,j];norm_num)⟩

end
end Three.RealPhase.Data.Family
