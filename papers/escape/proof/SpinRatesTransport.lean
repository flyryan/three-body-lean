import SpinRatesDecompose

/-! The drift specializes even when the other axis vanishes, because the rotating vector carries nonzero angular momentum. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


variable (K : Link g (RingHom.id ℝ))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma normal (p : K.vec x T) (q : K.vec y R) : K.vec (x ×₃ y) (T ×₃ R) := by
  intro j
  fin_cases j
  · exact K.sub (K.times (p 1) (q 2)) (K.times (p 2) (q 1))
  · exact K.sub (K.times (p 2) (q 0)) (K.times (p 0) (q 2))
  exact K.sub (K.times (p 0) (q 1)) (K.times (p 1) (q 0))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma carry (p : K.vec x T) (q : K.vec z R) (n : T≠0) :
    K.vec (drift x z) (drift T R) :=
  K.scale (K.inverse (K.dot p p) (Umbilic.pos n).ne') (normal K q p)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma rotate (w : Ruler.At m h ℓ S φ) (p : Pattern m t i ℓ S) :
    axis t (!i) (φ ∘ position) ×₃ axis t (!i) (φ ∘ velocity) =
      (φ.comp sc) ∘ (rotor m t i ℓ) := by
  have e : (!i)≠i := by cases i <;> decide
  rw [AxisRoom.axes w p.1 (fun r j => (p.2 r j).1),ite_eq_right e]

end
end Three.SpinRates
