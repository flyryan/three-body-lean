import TraceSweep

/-! Active rotations around an axis in a plane. The infinitesimal
criterion is nonzero even when the selected state is collinear. -/
namespace Three.RealPhase.Data.Trace
noncomputable section
open Symmetry Restriction MvPolynomial
variable {m : Data} {n ω ℓ : V ℝ} {D : Phase → Phase} {h : ℝ} {S : Set Snapshot}

lemma orthogonal_cross {a b : V ℝ} (v : a≠0) (w : b≠0) (p : a ⋆₃ b=0) : a ×₃ b≠0 := by
  have k := cross_sq a b
  rw [p,zero_pow (by decide : 2≠0),sub_zero] at k
  intro y
  rw [y,zero_dot] at k
  exact mul_ne_zero (norm_positive v).ne' (norm_positive w).ne' k.symm

lemma active (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (b : n≠0) (g : ∀ r∈S, Frame.inPlane n r) :
    ∃ ω : V ℝ, ω≠0 ∧ ω ⋆₃ n=0 ∧ ∀ D, m.Spin ω D → ¬Maintains D (equationsOf S) := by
  obtain ⟨r,j⟩ := has_snapshot ((same_prime s).mp p)
  let x := r.1.b-r.1.a
  have y : x≠0 := sub_ne_zero.mpr (s j).1.1.1.symm
  have t := orthogonal_cross y b (g _ j).1
  refine ⟨x ×₃ n,t,cross_dot_r _ _,?_⟩
  intro Z a u
  have e : Xcol∈columns := by simp [columns,Xcol]
  have f : Frame.dot n Xcol∈equationsOf S := by
    rintro _ ⟨z,k,rfl⟩
    rw [Frame.read_dot (s k).1,(Tilt.read_pair (s k).1).1,dot_comm]
    exact (g z k).1
  have d := u _ f _ (Set.mem_image_of_mem _ j)
  rw [a.read_turn (s j).1 (a.turns _ e),(Tilt.read_pair (s j).1).1,dot_comm,←dot_cycle] at d
  exact (norm_positive t).ne' d

lemma longitude (w : ω≠0) (q : ∀ r∈S, ω ⋆₃ area r=0) : planeRelation S := by
  obtain ⟨z,u,v⟩ := perpendicular ω
  obtain ⟨x,l⟩ := recover u v
  let F : Normals := (C ∘ ω) ⋆₃ X
  have e (y : V ℝ) : eval y F=ω ⋆₃ y := by
    rw [show F=(C ∘ ω) ⋆₃ X from rfl,map_dot,
      show eval y ∘ (C ∘ ω)=ω from funext fun _ => eval_C _,
      show eval y ∘ X=y from funext fun _ => eval_X _]
  refine ⟨F,⟨x,z,by rw [e,l];exact (norm_positive w).ne'⟩,?_⟩
  intro r k t
  change eval (t • area r) F=0
  rw [e,dot_mul,q r k,mul_zero]

lemma carry {T : Set Snapshot} (a : m.Spin ω D) (s : S ⊆ m.shell h ℓ)
    (l : T ⊆ m.shell h ℓ) (f : equationsOf T=core a.change.law (equationsOf S))
    (q : ∀ r∈S, ω ⋆₃ area r=0) : ∀ r∈T, ω ⋆₃ area r=0 := by
  have u : Frame.dot ω normalXY∈equationsOf T := by
    rw [f]
    apply core_fixed a.change.law
    · rw [a.turns_dot (Directions.spin_normal a),dot_cycle,cross_self,zero_dot]
    rintro _ ⟨r,k,rfl⟩
    rw [Frame.read_dot (s k).1,read_area (s k).1,q _ k]
  intro r k
  have y := u _ (Set.mem_image_of_mem _ k)
  rwa [Frame.read_dot (l k).1,read_area (l k).1] at y

end
end Three.RealPhase.Data.Trace
