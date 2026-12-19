import OvalSaturate

/-! At the generic point all simultaneous velocity replacements on the energy ellipse preserve the entire Cartesian ideal. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {Z : E → E} {t : Edge}


open MvPolynomial

def direction (φ : Phase →+* E) (t : Edge) := fun j => φ ∘ Axial.axis t j position

lemma old [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ) (a : Axes t S) :
    Along t (direction φ t) (φ ∘ velocity) :=
  Axial.along (a.nz w) (a.line w)

theorem generic [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (a : Axes t S) (n : ¬algebraicRates S)
    {v : Idx → E} (x : Along t (direction φ t) v)
    (e : weight m (φ.comp sc) v v=weight m (φ.comp sc) (φ ∘ velocity) (φ ∘ velocity))
    {F : CartesianRing} (b : F∈cartEquations S) :
    eval₂ (φ.comp sc) (Sum.elim v (φ ∘ position)) F=0 := by
  obtain ⟨Z,d,l,u⟩ := Jacobi.vertical w.valid w.kernel n
  obtain ⟨f,q⟩ := (Fibre.fixes_iff d).mp l
  have k : Z ∘ (φ ∘ position)=0 := funext q
  have y (j) : Z ∘ direction φ t j=0 := by
    rw [direction,hom,Axial.diff d,k,zero_axis]
  have r : Z ∘ (φ ∘ velocity)≠0 := fun e => u (congrFun e)
  refine saturate d f k y (a.nz w) r (heldWeight w d l) (old w a) x e F ?_
  rw [←cartRead,w.vanishes]
  rw [cart_comap w.valid] at b
  exact b

end
end Three.Oval
