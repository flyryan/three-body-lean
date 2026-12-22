import NormalMotionEquation

/-! The gradient equation is valid on all scaled copies of physical positions. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


lemma equation (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (v : f∈Directions.cone S)
    (w : t≠0) (i) : check m ℓ f t i∈Projective.cone S := by
  intro r j a
  have z (x y : V ℝ) : a • pack x y=pack (a • x) (a • y) := by
    funext i
    cases i <;> rfl
  rw [pair_eq,z,inspect,scaled_cross,cross_scaled,smul_smul,smul_smul,scaling,cross_scaled]
  by_cases b : a=0
  · rw [b,mul_zero,zero_smul]
    rfl
  have h := exact_turn s u v (mul_ne_zero (mul_ne_zero w b) b) j
  rw [area] at h
  rw [h,smul_zero]
  rfl

lemma freedom (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (v : f∈Directions.cone S)
    (w : t≠0) (h₁ : Restriction.All (Projective.cone S)) (j : r∈S)
    {a b c d : ℝ} (p : x=a • (r.1.b-r.1.a)+b • (r.1.c-r.1.b))
    (q : y=c • (r.1.b-r.1.a)+d • (r.1.c-r.1.b)) :
    (eval (t • (x ×₃ y)) ∘ grad f) ×₃ turn (α m) (β m) (γ m) ℓ x y=0 := by
  funext i
  rw [←inspect,p,q]
  exact h₁.closed (fun _ k => Projective.ordinary k j) a b c d _
    (equation s u v w i)

end
end Three.NormalMotion
