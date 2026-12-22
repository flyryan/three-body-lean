import OffsetTransfer

/-! A moving velocity on a shifted ellipse fills each real fibre where the frame specializes and the first direction survives. -/
namespace Three.Offset
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {Z : E → E} {x y : E} {u v c U Q : Idx → E}
  {a b e P W : Point} {z l : ℝ} {K : Link g (RingHom.id ℝ)}


theorem member (w : Ruler.At m h ℓ S φ) (cl : m.algebraicOnEnergy h S)
    (ok : m.Valid r) (e0 : m.energy r.1 r.2=h)
    {R : Link (φ.comp sc) (RingHom.id ℝ)}
    (base : R.vec (φ ∘ position) r.1.pair)
    (roots : ∀ j, R.rel (φ (rootVar j)) (dist r.1.pair j))
    (d : Law Z) (fixed : Fibre.Fixes φ Z) (s : Z ∘ (φ ∘ velocity)≠0)
    (j : Form m (φ.comp sc) Z u v c)
    (state : φ ∘ velocity=x • u+(y • v+c))
    (left : R.vec u a) (right : R.vec v b) (offset : R.vec c e)
    (nz : a≠0) (target : r.2.pair=z • a+(l • b+e)) : r∈S := by
  obtain ⟨B,P⟩ := (Fibre.fixes_iff d).mp fixed
  have δ : Delta (φ.comp sc) Z := ⟨d,B⟩
  obtain ⟨_,F,G⟩ := cl
  refine (G _ ok).mpr ⟨e0,?_⟩
  intro i
  have p : F i∈cartEquations S := fun _ a' => ((G _ (w.valid _ a')).mp a').2 _
  rw [cartVars]
  refine j.transfer (Q:=φ ∘ position) δ state s (heldWeight w d fixed) (funext P) base left right offset
    (Place.energy w ok e0 roots) nz target _ ?_
  rw [←cartRead,w.vanishes]
  rw [cart_comap w.valid] at p
  exact p

end
end Three.Offset
