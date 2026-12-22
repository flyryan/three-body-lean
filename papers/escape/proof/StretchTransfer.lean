import StretchSubstitution

/-! A polynomial identity after scaling at the generic point is a real polynomial identity on the whole family. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}
  {t : Edge}


open MvPolynomial
def Scales (t : Edge) (S : Set Snapshot) :=
  ∀ f∈positionEquations S, ∀ r∈S, ∀ a b : ℝ, eval (resize t r.1.pair a b) f=0

lemma sub_read (p : R) (t : Edge) (q : Point) (a b : ℝ) :
    eval q (substitute t a b p)=eval (resize t q a b) p := by
  rw [read_substitute,show eval q ∘ (X : Idx → R)=q from funext eval_X,
    show (eval q).comp C=RingHom.id ℝ from RingHom.ext (fun _ => eval_C _),
    eval_C,eval_C]
  rfl

lemma field_read (w : Ruler.At m h ℓ S φ) {p : R} :
    p∈positionEquations S ↔ eval₂ (φ.comp sc) (φ ∘ position) p=0 := by
  rw [Tilt.proj_eq w.valid]
  change embedQ p∈equationsOf S ↔ _
  rw [←w.vanishes]
  change (φ.comp embedQ) p=0 ↔ eval₂ ((φ.comp embedQ).comp C)
    ((φ.comp embedQ) ∘ X) p=0
  rw [read_poly]

theorem scales [CharZero E] (w : Ruler.At m h ℓ S φ)
    (g : Moves (φ.comp sc) t (φ ∘ position)) : Scales t S := by
  intro p k r i a b
  have z := g.lift ((field_read w).mp k) a (φ (sc b))
  have u : substitute t a b p∈positionEquations S := by
    rw [Tilt.proj_eq w.valid]
    change embedQ (substitute t a b p)∈equationsOf S
    rw [←w.vanishes,←RingHom.comp_apply,read_substitute]
    exact z
  rw [←sub_read]
  exact u r i

end
end Three.Stretch
