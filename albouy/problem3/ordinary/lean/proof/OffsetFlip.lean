import OffsetForm

/-! Reflection across either principal axis of the translated kinetic ellipse preserves the generic equations. -/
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


lemma Form.choose (d : Delta g Z) (w : U=x • u+(y • v+c)) (s : Z ∘ U≠0)
    (k : Z (weight m g U U)=0) : x≠0 ∧ Z y≠0 := by
  have a := j.ellipse d w s k
  have i := Oval.first d.law (fixDiv d.law a.fixK a.fixC)
    (fixDiv d.law a.fixA a.fixC) (secondSq a.atSeed (Oval.positive m g j.right).ne') a.active
  refine ⟨fun f => i (by rw [f,d.law.zero]),?_⟩
  have b := a.atSeed
  rw [add_comm] at b
  exact Oval.first d.law (fixDiv d.law a.fixK a.fixA)
    (fixDiv d.law a.fixC a.fixA) (secondSq b (Oval.positive m g j.left).ne') a.active.symm

theorem Form.flip (d : Delta g Z) (w : U=x • u+(y • v+c)) (s : Z ∘ U≠0)
    (k : Z (weight m g U U)=0) (q : Z ∘ Q=0) (f : CartesianRing)
    (h : eval₂ g (Sum.elim U Q) f=0) :
    eval₂ g (Sum.elim ((-x) • u+(y • v+c)) Q) f=0 := by
  have a := j.ellipse d w s k
  refine a.transfer d.law (Oval.positive m g j.left) (Oval.positive m g j.right) d.fixed ?_ f h
  rintro b (i|i)
  · rw [Sum.elim_inl,Sum.elim_inl,w,←add_assoc,←add_assoc]
    exact (reflects b (congrFun j.fu i) (congrFun j.fv i)).add (Oval.scalar (congrFun j.fc i))
  exact Oval.scalar (congrFun q i)

end
end Three.Offset
