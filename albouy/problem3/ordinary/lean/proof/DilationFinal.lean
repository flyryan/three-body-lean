import DilationOutcome

/-! If a non-isosceles family admits uniform dilation of the position equations, then it admits every change of the two columns. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem all (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (e : conical S) (b : ¬m.isosceles S) :
    Restriction.All (positionEquations S) := by
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,j⟩ := actual w v n a t
  apply total w
  by_contra u
  exact b (lift_symmetry w v (j.symmetric u (recover_scale w (differential e))
    (read_newton w n t) (matrix_force m _)))

lemma normal (q : Restriction.All (positionEquations S)) (u : positionEquations S≠⊥) :
    planeRelation S := by
  obtain ⟨p,l,k⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
  obtain ⟨a,b,t⟩ := visible_normal k
  obtain ⟨x,y,_,i⟩ := clear_pair t
  rw [eval_area] at i
  refine ⟨inNormal a b p,⟨x,y,i⟩,?_⟩
  intro r j h
  rw [eval_normal,shear,shear]
  exact q.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ e => e r j) _ _ _ _ _ l

theorem alternatives (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (e : conical S) :
    m.isosceles S ∨ positionEquations S=⊥ ∨
      planeRelation S ∧ Restriction.All (positionEquations S) ∧
        (positionEquations S).height≤2 := by
  by_cases i : m.isosceles S
  · exact Or.inl i
  have t := all s p v n a e i
  obtain ⟨r,j,u⟩ := n
  by_cases l : positionEquations S=⊥
  · exact Or.inr (.inl l)
  exact Or.inr (.inr ⟨normal t l,t,
    Freedom.four t (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) u (fun _ k => k r j)⟩)

end
end Three.Dilation
