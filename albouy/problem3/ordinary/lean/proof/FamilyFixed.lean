import FamilyDirections

/-! For a common fixed plane the first sweep gives a variable family
of planes perpendicular to a common axis. A second removes the
remaining restriction. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Symmetry Restriction
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ω : V ℝ} {D : Phase → Phase}
  {r x : Snapshot}

lemma at_normal (b : onePlane S) (k : r∈S) : ∀ x∈S, Frame.inPlane (area r) x := by
  obtain ⟨n,w,g⟩ := b
  obtain ⟨c,e⟩ := Restriction.parallel w (g _ k)
  intro x i
  obtain ⟨l,t,u,v⟩ := g x i
  rw [e,Frame.inPlane,dot_mul,dot_mul,dot_mul,dot_mul,l,t,u,v,mul_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma unstable_fixed (s : S ⊆ m.shell h 0) (a : m.Spin ω D)
    (k : r∈S) (n : area r≠0) (b : onePlane S)
    (y : ω≠0) (u : ω ⋆₃ area r=0) : ¬Maintains D (equationsOf S) := by
  intro j
  have t := Trace.orthogonal_cross y n u
  have f : Frame.dot (ω ×₃ area r) normalXY∈equationsOf S := by
    rintro _ ⟨z,g,rfl⟩
    obtain ⟨c,i⟩ := Restriction.parallel n (at_normal b k z g)
    rw [Frame.read_dot (s g).1,read_area (s g).1,i,dot_mul,cross_dot_r,mul_zero]
  have e := j _ f _ (Set.mem_image_of_mem _ k)
  rw [a.read_turn (s k).1 (Directions.spin_normal a),read_area (s k).1] at e
  exact (norm_positive t).ne' e

lemma first_step (g : Preserved m h S) (b : onePlane S) (k : r∈S) (n : area r≠0) :
    ∃ T, S ⊆ T ∧ Preserved m h T ∧ planeRelation T ∧ ¬onePlane T ∧
      (cartEquations S).height=(cartEquations T).height+1 ∧
      ∃ ω D, ∃ a : m.Spin ω D, equationsOf T=core a.change.law (equationsOf S) := by
  obtain ⟨ω,y,u⟩ := perpendicular (area r)
  obtain ⟨D,a⟩ := m.spin ω
  obtain ⟨T,i,l,_,e,t,z⟩ := g.rotate a (unstable_fixed g.level a k n b y u)
  refine ⟨T,i,l,Trace.longitude y (Trace.carry a g.level l.level t ?_),
    fun q => unstable_fixed l.level a (i k) n q y u z,e,ω,D,a,t⟩
  intro x j
  obtain ⟨c,f⟩ := Restriction.parallel n (at_normal b k x j)
  rw [f,dot_mul,u,mul_zero]

theorem two_steps (g : Preserved m h S) (b : onePlane S) (k : r∈S) (n : area r≠0) :
    ∃ T, Enlargement m h S T 2 ∧ axial m T (area r) ∧
      ∃ ω D, ∃ a : m.Spin ω D, ∃ w Z, ∃ d : m.Spin w Z,
        equationsOf T=core d.change.law (core a.change.law (equationsOf S)) := by
  obtain ⟨U,i,l,v,q,e,ω,D,a,x⟩ := first_step g b k n
  obtain ⟨T,f,t,w,Z,d,y⟩ := one_step l v q (i k) n
  refine ⟨T,⟨i.trans f.contains,f.family,f.algebraic,f.free,?_⟩,t,ω,D,a,w,Z,d,?_⟩
  · rw [e,f.loss,add_assoc,show (1:ℕ∞)+1=2 by norm_num]
  · rwa [x] at y

end
end Three.RealPhase.Data.Family
