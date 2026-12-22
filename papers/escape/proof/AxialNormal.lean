import AxialRegular

/-! Independent changes of the base and altitude. The unsquared orthogonality polynomial has nonzero position differential at every admissible configuration. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}


open MvPolynomial
def arrange {E : Type} [Field E] (t : Edge) (x y : V E) : Idx → E :=
  match t with
  | .x => pack x (fun i => (y i-x i)/2)
  | .y => pack (fun i => (y i-x i)/2) x
  | .z => pack (fun i => (x i+y i)/2) (fun i => (x i-y i)/2)

lemma base_alt {E : Type} [Field E] [CharZero E] (t) (x y : V E) :
    B t (arrange t x y)=x ∧ H t (arrange t x y)=y := by
  constructor <;> funext i <;> cases t <;>
    simp [B,H,sides,arrange,pack] <;> ring

def normal (t : Edge) : R :=
  (axis t false X) ⋆₃ (axis t true X)

lemma read_normal (q : Point) (t) :
    eval q (normal t)=B t q ⋆₃ H t q := by
  rw [normal,map_dot,hom,hom,show eval q ∘ (X : Idx → R)=q from funext eval_X]
  rfl

lemma shift_normal {T : R → ℝ} {q : Point} (d : Rule (eval q) T) (t) :
    T (normal t) = B t (T ∘ X) ⋆₃ H t q + B t q ⋆₃ H t (T ∘ X) := by
  rw [normal,d.dot3d,diff d,diff d,hom,hom,show eval q ∘ (X : Idx → R)=q from funext eval_X]
  rfl

end
end Three.Axial
