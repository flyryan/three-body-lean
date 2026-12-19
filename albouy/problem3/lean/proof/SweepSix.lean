import SweepMinimal

/-! Complete result for the orientation-restricted branch at zero
angular momentum. Each prime component has one fixed plane, through
all lineups. A converse follows without assuming preservation. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}

def onePlane (S : Set Snapshot) :=
  ∃ n : V ℝ, n≠0 ∧ ∀ r∈S, Frame.inPlane n r

lemma one_relation (s : onePlane S) : planeRelation S := by
  obtain ⟨n,v,a⟩ := s
  obtain ⟨A⟩ := Frame.axes n
  obtain ⟨x,l⟩ := recover v (x:=A.i) (by rw [dot_comm,A.il])
  let F : Normals := (C ∘ A.i) ⋆₃ X
  have e (z : V ℝ) : eval z F=A.i ⋆₃ z := by
    rw [show F=(C ∘ A.i) ⋆₃ X from rfl,map_dot,
      show eval z ∘ (C ∘ A.i)=A.i from funext fun _ => eval_C _,
      show eval z ∘ X=z from funext fun _ => eval_X _]
  refine ⟨F,⟨x,n,by rw [e,l];exact (norm_positive A.hi).ne'⟩,?_⟩
  intro r k t
  obtain ⟨d,j⟩ := Restriction.parallel v (a _ k)
  change eval (t • area r) F=0
  rw [e,j,dot_mul,dot_mul,A.il,mul_zero,mul_zero]

theorem six_triangle (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height≤6) (u : m.Persists S) : ∃ r∈S, area r≠0 := by
  have v : ∀ r∈S, m.Valid r := fun _ k => (s k).1
  rw [cartesian_count v] at t
  exact noncollinear_six s ((same_prime s).mp p) (invariant_set v u) t

theorem six_plane (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=6) (u : m.Persists S)
    (b : planeRelation S) : onePlane S := by
  obtain ⟨r,k,v⟩ := six_triangle s p t.le u
  exact ⟨_,v,Directions.common_plane s u p t b k v⟩

theorem six_zero (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=6) (c : m.algebraicOnEnergy h S) :
    (m.Persists S ∧ planeRelation S) ↔ onePlane S := by
  constructor
  · exact fun w => six_plane s p t w.1 w.2
  intro a
  have j := one_relation a
  obtain ⟨n,v,w⟩ := a
  exact ⟨Flat.suffices_plane s p t.le c v w,j⟩

theorem six_or_rotations (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=6) (u : m.Persists S) :
    onePlane S ∨ (¬planeRelation S ∧ ∀ ω D, m.Spin ω D → Maintains D (equationsOf S)) := by
  by_cases w : planeRelation S
  · exact Or.inl (six_plane s p t u w)
  exact Or.inr ⟨w,fun _ _ a => a.rigid_plane s (cross_zero _) u p t (Or.inr w)⟩

end
end Three.RealPhase.Data
