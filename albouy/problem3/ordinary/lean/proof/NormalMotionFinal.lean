import NormalMotionPlanes

/-! At nonzero angular momentum every homogeneous position equation is either vacuous or a consequence of the common plane. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (l : ℓ≠0)
    (a : ¬algebraicRates S) (b : ¬m.isosceles S) :
    (Projective.cone S=⊥ ∧ ¬planeRelation S ∧ ¬onePlane S) ∨
    (Projective.cone S=planar ℓ ∧ planeRelation S ∧ ∀ r∈S, inPlane ℓ r) := by
  obtain ⟨c,_,e⟩ := Projective.positions s p u n a b
  by_cases i : planeRelation S
  · have k := normal s p u n c i
    exact Or.inr ⟨cone_eq n c l k,i,k⟩
  exact Or.inl ⟨Classical.byContradiction fun q => i (e.mp q),i,fun w => i (one_relation w)⟩

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0) (l : ℓ≠0)
    (b : ¬m.isosceles S) (q : ¬onePlane S) (w : Projective.cone S≠⊥) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    rcases classify s p u n l y b with h|h
    · exact w h.1
    exact q ⟨ℓ,l,h.2.2⟩
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.NormalMotion
