import SpinTurnRoute

/-! Lift the line, plane and genuine rotation statements to the same point. -/
namespace Three.SpinTurn
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.Place
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D F Z : E → E} {c d : E} {x y u v z : V E} {Q U A : Idx → E}
  {o e : V E} {R T W : V ℝ}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma mapped_ne (g : ℝ →+* E) (n : R≠0) : g ∘ R≠0 := by
  intro e
  exact n (funext fun i => g.injective ((congrFun e i).trans (map_zero g).symm))

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma mapped_zero (g : ℝ →+* E) : g ∘ (0 : V ℝ)=0 := funext fun _ => map_zero _

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma read (w : Ruler.At m h ℓ S φ) (p : Pattern m t i ℓ S) :
    axis t i (φ ∘ position) ×₃ ((φ.comp sc) ∘ ℓ)=0 ∧
      ((φ.comp sc) ∘ ℓ) ⋆₃ axis t (!i) (φ ∘ position)=0 := by
  have v (r) (s : r∈S) : observe (relative r) ∘ (sc ∘ ℓ)=ℓ :=
    funext fun _ => read_scalar (w.valid r s) _
  change axis t i _ ×₃ (φ ∘ (sc ∘ ℓ))=0 ∧ (φ ∘ (sc ∘ ℓ)) ⋆₃ axis t (!i) _=0
  constructor
  · rw [←Axial.hom,←map_cross,SpinAxis.vector w]
    intro r s
    rw [map_cross,Axial.hom,read_q (w.valid r s),v r s]
    exact (p.2 _ s).2.1.1
  rw [←Axial.hom,←map_dot,SpinAxis.value w]
  intro r s
  rw [map_dot,Axial.hom,read_q (w.valid r s),v r s]
  exact (p.2 _ s).2.1.2

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma spin (w : Ruler.At m h ℓ S φ) (p : Pattern m t i ℓ S) (b : ℓ≠0)
    (d : Law F) (u : F ∘ (φ ∘ position)=φ ∘ velocity) :
    axis t (!i) (φ ∘ position) ×₃ (F ∘ axis t (!i) (φ ∘ position))≠0 := by
  have e : (!i)≠i := by cases i <;> decide
  rw [SpinAxis.derivative d u,AxisRoom.axes w p.1 (fun r j => (p.2 r j).1),ite_eq_right e]
  exact mapped_ne _ (rotor_ne m t i b)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma rescale (d : Law F) (q : x ×₃ (F ∘ x)≠0) (n : c≠0) :
    (c • x) ×₃ (F ∘ (c • x))≠0 := by
  rw [dif_smul d,scaled_cross,cross_sum,cross_scaled,cross_scaled,cross_self,smul_zero,zero_add]
  exact smul_ne_zero n (smul_ne_zero n q)

end
end Three.SpinTurn
