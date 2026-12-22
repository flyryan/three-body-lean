import FamilyExpansion

/-! Two distinct plane normals select an axis that separates them.
The rotation about that axis removes all algebraic restrictions on
directions in a single step. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ω : V ℝ} {D : Phase → Phase}
  {r x : Snapshot}

lemma common (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (k : r∈S) (n : area r≠0)
    (b : ∀ x∈S, ∃ t : ℝ, area x=t • area r) :
    ∀ x∈S, Frame.inPlane (area r) x := by
  obtain ⟨i,y⟩ := exists_coord n
  have q := (same_prime s).mp p
  have e : normalXY i∉equationsOf S := fun a =>
    y ((congrFun (read_area (s k).1) i).symm.trans (a _ (Set.mem_image_of_mem _ k)))
  intro x j
  apply (Frame.plane_columns (s j).1).mpr
  intro v d
  suffices Frame.dot (area r) v∈equationsOf S from this _ (Set.mem_image_of_mem _ j)
  apply (q.mem_or_mem (show normalXY i*Frame.dot (area r) v∈equationsOf S from ?_)).resolve_left e
  rintro _ ⟨a,w,rfl⟩
  rw [map_mul,show observe (relative a) (normalXY i)=area a i from
      congrFun (read_area (s w).1) i,Frame.read_dot (s w).1]
  have l := (Frame.plane_columns (s w).1).mp (spontaneous (s w)) _ d
  rw [Frame.read_dot (s w).1] at l
  obtain ⟨c,z⟩ := b _ w
  rw [z,mul_dot] at l
  rw [z,Pi.smul_apply,smul_eq_mul,mul_comm c,mul_assoc,l,mul_zero]

lemma choose_axis (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (k : r∈S) (n : area r≠0) (q : ¬onePlane S) :
    ∃ ω : V ℝ, ω≠0 ∧ ω ⋆₃ area r=0 ∧ ∃ x∈S, ω ⋆₃ area x≠0 := by
  by_contra! e
  apply q
  refine ⟨area r,n,common s p k n ?_⟩
  intro x w
  apply tilt_real n
  funext i
  rw [←unit_dot (area r ×₃ area x),dot_cycle]
  by_cases b : (unit i : V ℝ) ×₃ area r=0
  · rw [b,zero_dot];rfl
  exact e _ b (cross_dot_r _ _) x w

lemma cannot_turn (g : Preserved m h S) (a : m.Spin ω D) (v : planeRelation S)
    (k : r∈S) (n : area r≠0) (u : ω ⋆₃ area r=0)
    (j : x∈S) (w : ω ⋆₃ area x≠0) : ¬Maintains D (equationsOf S) := by
  intro z
  have y := Directions.perpendicular a (fun _ i => (g.level i).1)
    ((same_prime g.level).mp g.prime) z v k n u
  have b := y _ (Set.mem_image_of_mem _ j)
  rw [map_dot,read_area (g.level j).1,
    show observe (relative x) ∘ (sc ∘ ω)=ω from funext fun _ => read_scalar (g.level j).1 _] at b
  exact w b

theorem one_step (g : Preserved m h S) (b : planeRelation S) (q : ¬onePlane S)
    (k : r∈S) (n : area r≠0) :
    ∃ T, Enlargement m h S T 1 ∧ axial m T (area r) ∧
      ∃ ω D, ∃ a : m.Spin ω D, equationsOf T=core a.change.law (equationsOf S) := by
  obtain ⟨ω,y,u,x,j,w⟩ := choose_axis g.level g.prime k n q
  obtain ⟨D,a⟩ := m.spin ω
  obtain ⟨T,i,l,c,e,t,z⟩ := g.rotate a (cannot_turn g a b k n u j w)
  exact ⟨T,⟨i,l,c,fun v => cannot_turn l a v (i k) n u (i j) w z,e⟩,
    ⟨ω,y,u,D,a,z⟩,ω,D,a,t⟩

end
end Three.RealPhase.Data.Family
