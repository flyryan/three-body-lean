import OffsetFlip

/-! Specialize the free coordinate first. The energy then fixes the square of the other coordinate, including zero. -/
namespace Three.Offset
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {Z : E → E} {x y : E} {u v c U Q : Idx → E}
  {a b e P W : Point} {z l : ℝ} {K : Link g (RingHom.id ℝ)}

variable (j : Form m g Z u v c)
include j


theorem Form.transfer (d : Delta g Z) (w : U=x • u+(y • v+c)) (s : Z ∘ U≠0)
    (k : Z (weight m g U U)=0) (q : Z ∘ Q=0)
    (base : K.vec Q P) (left : K.vec u a) (right : K.vec v b) (offset : K.vec c e)
    (energy : K.rel (weight m g U U) (weight m (RingHom.id ℝ) W W)) (nz : a≠0)
    (target : W=z • a+(l • b+e)) (f : CartesianRing)
    (old : eval₂ g (Sum.elim U Q) f=0) :
    eval (Sum.elim W P) f=0 := by
  obtain ⟨hx,hy⟩ := j.choose d w s k
  obtain ⟨R,H,V⟩ := freely d hy (g l)
  have fixedVec {r : Idx → E} {t : Point} (p : K.vec r t)
      (i : Z ∘ r=0) : (R.comp K).vec r t :=
    fun α => ⟨_,H _ (congrFun i α),p α⟩
  have rel : (R.comp K).rel y l := ⟨_,V,K.const l⟩
  have p := fixedVec left j.fu
  have b' := (R.comp K).sum ((R.comp K).scale rel (fixedVec right j.fv))
    (fixedVec offset j.fc)
  have h : (R.comp K).rel (weight m g U U) (weight m (RingHom.id ℝ) W W) :=
    ⟨_,H _ k,energy⟩
  have opp := j.flip d w s k q f old
  rw [w,target] at h
  rw [w] at old
  rw [target]
  exact Place.transfer (fixedVec base q) p b' (Place.square p b' (j.perp y) nz h)
    hx f old opp

end
end Three.Offset
