import NormalMotionGradient

/-! A polynomial test for the derivative of the plane restriction. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


def plane (t : ℝ) : Normals →+* R := eval₂Hom C ((C t:R) • (Xd ×₃ Yd))

def check (m : Data) (ℓ : V ℝ) (f : Normals) (t : ℝ) :=
  (plane t ∘ grad f) ×₃ turn (C (α m)) (C (β m)) (C (γ m)) (C ∘ ℓ) Xd Yd

lemma sample (x y : V ℝ) (t : ℝ) :
    (eval (pack x y)).comp (plane t)=eval (t • (x ×₃ y)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,plane,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,plane,eval₂Hom_X',Pi.smul_apply,smul_eq_mul,map_mul,eval_C,
    eval_X,Pi.smul_apply,smul_eq_mul]
  have k := eval_area x y (X i)
  rw [atArea,eval₂Hom_X',eval_X] at k
  exact congrArg (t*·) k

lemma inspect (x y : V ℝ) (i) :
    eval (pack x y) (check m ℓ f t i)=((eval (t • (x ×₃ y)) ∘ grad f) ×₃
      turn (α m) (β m) (γ m) ℓ x y) i := by
  change (eval (pack x y) ∘ check m ℓ f t) i=_
  rw [check,map_cross,map_turn,eval_C,eval_C,eval_C,
    show eval (pack x y) ∘ (C ∘ ℓ)=ℓ from funext fun _ => eval_C _,
    show eval (pack x y) ∘ Xd=x from funext fun _ => eval_X _,
    show eval (pack x y) ∘ Yd=y from funext fun _ => eval_X _,
    ←Function.comp_assoc]
  exact congrArg (fun g : Normals →+* ℝ => ((g ∘ grad f) ×₃
    turn (α m) (β m) (γ m) ℓ x y) i) (sample x y t)

end
end Three.NormalMotion
