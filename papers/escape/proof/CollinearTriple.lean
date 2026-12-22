import CollinearGaps

/-! Recover also the third positive length from the position and its directed bearing. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {σ : Edge → ℝ} {k : Link (φ.comp sc) (RingHom.id ℝ)} {J : V ℝ → Prop}


lemma magnitude (φ : Phase →+* E) (j) :
    B j (φ ∘ position) ⋆₃ Place.unit φ j=φ (rootVar j) := by
  rw [Place.unit,normed,dot_mul,←base2,inv_mul_cancel_left₀ (Place.radius _ _)]

lemma realSize (v : m.Valid r) (j) :
    B j r.1.pair ⋆₃ bearing j r.1.pair=dist r.1.pair j := by
  have i := magnitude (observe (relative r)) j
  rw [read_q v,shot v,Jacobi.root_value v] at i
  exact i

lemma recover (v : m.Valid r) (d : Same φ σ) (o : Order σ r.1.pair)
    (e : k.vec (Place.unit φ .x) (bearing .x r.1.pair))
    (a : k.rel (φ (rootVar .x)) (dist r.1.pair .x))
    (b : k.rel (φ (rootVar .y)) (dist r.1.pair .y)) :
    k.vec (φ ∘ position) r.1.pair ∧ ∀ j, k.rel (φ (rootVar j)) (dist r.1.pair j) := by
  have f (j) := reassemble d o e j
  have z : k.vec (φ ∘ position) r.1.pair := by
    rintro (i|i)
    · exact undo .x (f .x) a (Place.positive v .x).ne' i
    exact undo .y (f .y) b (Place.positive v .y).ne' i
  refine ⟨z,fun j => ?_⟩
  rw [←magnitude,←realSize v]
  exact k.dot (k.axis z j false) (f j)

end
end Three.Collinear
