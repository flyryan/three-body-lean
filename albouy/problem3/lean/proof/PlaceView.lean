import PlaceRead

/-! The directed base and the signed altitude as six real coordinates. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}

open MvPolynomial


def bearing (t : Edge) (q : Point) := normed (B t q) (dist q t)

def frame (t : Edge) (x : V Phase) := pack (invVar t • B t position) x

def unit (φ : Phase →+* E) (t : Edge) := normed (B t (φ ∘ position)) (φ (rootVar t))

lemma readFrame (φ : Phase →+* E) (t : Edge) (x : V Phase) :
    φ ∘ frame t x=pack (unit φ t) (φ ∘ x) := by
  have u : φ ∘ B t position=B t (φ ∘ position) := hom φ t false position
  funext i
  rcases i with i|i
  · change φ (invVar t*B t position i)=(φ (rootVar t))⁻¹*B t (φ ∘ position) i
    rw [map_mul,Fibre.inverse]
    exact congrArg (_ * ·) (congrFun u i)
  rfl

lemma shot (v : m.Valid r) (t) :
    unit (observe (relative r)) t=bearing t r.1.pair := by
  rw [unit,read_q v,Jacobi.root_value v];rfl

lemma survey (w : Ruler.At m h ℓ S φ) (t : Edge) (b : Idx → Phase) (p : R) :
    eval₂ (φ.comp sc) (pack (unit φ t) (Axial.H t (φ ∘ b))) p=0 ↔
    ∀ r∈S, eval (pack (bearing t r.1.pair) (Axial.H t (observe (relative r) ∘ b))) p=0 := by
  have y (f : Phase →+* E) : f ∘ Axial.H t b=Axial.H t (f ∘ b) := hom f t true b
  have d := phase w (frame t (Axial.H t b)) p
  rw [readFrame,y] at d
  refine d.trans ?_
  apply forall_congr'
  intro r
  apply forall_congr'
  intro i
  have c : observe (relative r) ∘ Axial.H t b=Axial.H t (observe (relative r) ∘ b) :=
    hom _ t true b
  rw [readFrame,shot (w.valid r i),c]

end
end Three.Place
