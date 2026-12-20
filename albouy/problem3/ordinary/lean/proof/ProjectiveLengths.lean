import ProjectiveParallel

/-! An equation on the lengths forces isosceles symmetry for any angular vector. -/
namespace Three.Projective
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial


theorem transverse (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (b : ¬m.isosceles S) (u : ℓ≠0) : ∃ r∈S, area r ⋆₃ ℓ≠0 := by
  by_contra z
  push Not at z
  have e := parallel s v z
  have w := all s p v n a b
  obtain ⟨r,j,t⟩ := n
  have q := Tilt.shear_test (a:=α m) (b:=β m) (c:=γ m) (l:=ℓ)
    (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b)
    (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)).ne' t (by
      intro d k f g
      rw [←Tilt.read_test]
      exact w.closed (fun _ h => ordinary h j) d k f g _ e)
  apply u
  exact perp_zero (c:=area r) (norm_positive t).ne'
    ((dot_comm _ _).trans q.1) ((dot_comm _ _).trans q.2) (z r j)

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S) :
    Shape.lengths S ↔ m.isosceles S := by
  refine ⟨fun l => ?_,fun i => i.lengths⟩
  by_cases t : ℓ=0
  · subst ℓ
    exact isosceles_of_lengths s p v n l a
  by_contra b
  exact b (_root_.Three.Circle.angled s p v (transverse s p v n a b t) a l)

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (l : Shape.lengths S)
    (z : ¬m.isosceles S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    exact z ((classify s p v n y).mp l)
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.Projective
