import PhaseStartFinal

/-! Translate the perpendicular vector along the angular momentum direction. -/
namespace Three.PhaseLower
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def plane (t : Edge) (j : Bool) (ℓ : V ℝ) : R := (C ∘ ℓ) ⋆₃ Axial.axis t (!j) X

def move (t : Edge) (j : Bool) (ℓ : V ℝ) : R → R :=
  derivVec (C ∘ Stretch.slide t (!j) ℓ)

lemma law (t : Edge) (j) (ℓ) : Law (move t j ℓ) := deriv_law _

lemma measured (q : Point) :
    eval q (plane t j ℓ)=ℓ ⋆₃ Axial.axis t (!j) q := by
  rw [plane,map_dot,hom,show eval q ∘ (C ∘ ℓ)=ℓ from funext fun _=>eval_C _,
    show eval q ∘ (X : Idx → R)=q from funext eval_X]

lemma slides (i : Bool) :
    move t j ℓ ∘ Axial.axis t i X=C ∘ Axial.axis t i (Stretch.slide t (!j) ℓ) := by
  rw [diff (law t j ℓ),show move t j ℓ ∘ X=C ∘ Stretch.slide t (!j) ℓ from funext (derivVec_X _),hom]

lemma varies (t : Edge) (j) (ℓ) :
    move t j ℓ (plane t j ℓ)=C (ℓ ⋆₃ ℓ) := by
  have c : move t j ℓ ∘ (C ∘ ℓ)=0:=by
    funext i
    simp only [Function.comp_apply,move,derivVec_C,Pi.zero_apply]
  rw [plane,dif_dot (law t j ℓ),c,zero_dot,zero_add,slides,selfSlide,map_dot]

end
end Three.PhaseLower
