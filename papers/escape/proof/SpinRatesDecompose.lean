import SpinRatesFrame

/-! Resolve both velocity slots, including a zero position slot on the spin line. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


lemma split (no : o≠0) (hp : axis t i U ×₃ o=0)
    (rot : x ×₃ axis t (!i) U=z) (nz : z≠0) :
    ∃ a b : E, U=a • Stretch.slide t i o+
      (b • Stretch.slide t (!i) x+Stretch.slide t (!i) (drift x z)) := by
  have nx : x≠0 := fun e => nz (by rw [←rot,e,zero_cross])
  have ne : (!i)≠i := by cases i <;> decide
  rw [cross_flip,neg_eq_zero] at hp
  obtain ⟨a,e⟩ := Symmetry.Gram.Coordinates.proportional hp (Umbilic.pos no).ne'
  obtain ⟨b,f⟩ := radial nx rot
  refine ⟨a,b,sub_eq_zero.mp (determines t ?_)⟩
  intro j
  rw [Axial.sub,Axial.add,Axial.add,Axial.scale,Axial.scale]
  by_cases p : j=i
  · rw [p,selfSlide,otherSlide ne.symm,otherSlide ne.symm,smul_zero,add_zero,add_zero,e,sub_self]
  have h : j=(!i) := by cases i <;> cases j <;> first | rfl | exact False.elim (p rfl)
  rw [h,selfSlide,selfSlide,otherSlide ne,smul_zero,zero_add,f,sub_self]

lemma still (b : ℓ≠0) (p : Sector t i ℓ r) : SpinAxis.Fixed t i r := by
  have h := p.1.1
  rw [cross_flip,neg_eq_zero] at h
  obtain ⟨a,j⟩ := Symmetry.Gram.Coordinates.proportional h (Umbilic.pos b).ne'
  unfold SpinAxis.Fixed
  rw [j,scaled_cross,cross_flip,p.2.1,neg_zero,smul_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma velocity_line (w : Ruler.At m h ℓ S φ) (p : Pattern m t i ℓ S) :
    axis t i (φ ∘ velocity) ×₃ ((φ.comp sc) ∘ ℓ)=0 := by
  change axis t i _ ×₃ (φ ∘ (sc ∘ ℓ))=0
  rw [←Axial.hom,←map_cross,SpinAxis.vector w]
  intro r s
  have v : observe (relative r) ∘ (sc ∘ ℓ)=ℓ :=
    funext fun _ => read_scalar (w.valid r s) _
  rw [map_cross,Axial.hom,read_v (w.valid r s),v]
  exact (p.2 _ s).2.2.1

end
end Three.SpinRates
