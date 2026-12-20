import ReachTwo

/-! The three positive lengths retain the orientation and order information at straight positions. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {κ : Link (φ.comp sc) (RingHom.id ℝ)} {u : Triple} {e : V ℝ} {N : V E}
  {O T : Idx → E} {o w : Point} {z : ℝ}


open MvPolynomial

lemma order {σ : Edge → ℝ} (v : m.Valid r) (b : PointAt φ r.1.pair κ) (a : Collinear.Same φ σ) :
    Collinear.Order σ r.1.pair := by
  intro j
  apply sub_eq_zero.mp
  have u := b.bearing v rfl j
  have t := κ.scale (κ.const (σ j)) (b.bearing v rfl .x)
  have g := κ.difference u t
  exact funext fun i => κ.vanish (g i) (congrFun (sub_eq_zero.mpr (a j)) i)

lemma ray (d : Ruler.At m h ℓ S φ) (v : m.Valid r) (b : PointAt φ r.1.pair κ) :
    Collinear.ray S (Place.bearing .x r.1.pair) := by
  have i : κ.vec (pack (Place.unit φ .x) 0) (pack (Place.bearing .x r.1.pair) 0) := by
    rintro (j|j)
    · exact b.bearing v rfl .x j
    exact κ.zero
  have z {A : Type} [Field A] (f : Phase →+* A) :
      f ∘ Place.frame .x 0=pack (Place.unit f .x) 0 := by
    rw [readFrame,show f ∘ (0 : V Phase)=0 from funext fun _ => map_zero _]
  intro f h
  apply κ.vanish (κ.eval i f)
  rw [←z]
  apply (Place.phase d (Place.frame .x 0) f).mpr
  intro q j
  rw [z,shot (d.valid q j)]
  exact h q j

end
end Three.Reach
