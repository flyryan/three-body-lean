import ProjectiveLengths

/-! Without isosceles symmetry, all scale-independent position equations come from restrictions on the plane. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


lemma normal (q : Restriction.All (cone S)) : cone S≠⊥ ↔ planeRelation S := by
  constructor
  · intro u
    obtain ⟨p,l,k⟩ := Submodule.exists_mem_ne_zero_of_ne_bot u
    obtain ⟨a,b,t⟩ := visible_normal k
    obtain ⟨x,y,_,i⟩ := clear_pair t
    rw [eval_area] at i
    refine ⟨inNormal a b p,⟨x,y,i⟩,?_⟩
    intro r j h
    rw [eval_normal,shear,shear]
    exact q.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ e => ordinary e j) _ _ _ _ _ l
  rintro ⟨F,k,t⟩ h
  apply area_nz k
  apply Ideal.mem_bot.mp
  rw [←h]
  intro r j a
  have z (x y : V ℝ) : a • pack x y=pack (a • x) (a • y) := by
    funext i
    cases i <;> rfl
  rw [pair_eq,z,eval_area,cross_scaled,scaled_cross,smul_smul]
  exact t r j _

theorem positions (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (b : ¬m.isosceles S) :
    Restriction.All (cone S) ∧ (cone S).height≤2 ∧ (cone S≠⊥ ↔ planeRelation S) := by
  have w := all s p v n a b
  obtain ⟨r,j,u⟩ := n
  exact ⟨w,Freedom.four w (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) u
    (fun _ k => ordinary k j),normal w⟩

end
end Three.Projective
