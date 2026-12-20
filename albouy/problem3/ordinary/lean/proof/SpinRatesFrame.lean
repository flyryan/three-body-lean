import SpinRatesMetric

/-! Velocity directions and offset in the two possible spatial orientations. -/
namespace Three.SpinRates
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic _root_.Three.Dilation _root_.Three.Oval _root_.Three.Place MvPolynomial _root_.Three.SpinAxis _root_.Three.AxisRoom _root_.Three.SpinTurn _root_.Three.Stretch
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {i : Bool} {g : ℝ →+* E} {φ : Phase →+* E}
  {D Z : E → E} {x y w z o : V E} {Q U a b : Idx → E}
  {R T W : V ℝ} {q v : Point}


def drift (x z : V E) : V E := (x ⋆₃ x)⁻¹ • (z ×₃ x)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma perpendicular (x z : V E) : x ⋆₃ drift x z=0 := by
  rw [drift,dot_comm,mul_dot,cross_dot_r,mul_zero]

lemma radial (n : x≠0) (k : x ×₃ y=z) :
    ∃ b : E, y=b • x+drift x z := by
  have a := (Umbilic.pos n).ne'
  refine ⟨(x ⋆₃ x)⁻¹*(x ⋆₃ y),?_⟩
  rw [drift,←k,cross_double,smul_sub,mul_smul,inv_smul_smul₀ a]
  abel

lemma slide_nonzero (t : Edge) (i) (n : x≠0) : Stretch.slide t i x≠0 := by
  intro h
  have a := selfSlide t i x
  rw [h,zero_axis] at a
  exact n a.symm

lemma affixed (t : Edge) (i) (d : Law Z) (h : Z ∘ x=0) :
    Z ∘ Stretch.slide t i x=0 :=
  railFixed (p:=fun _ => x) t d (fun _ => h) i

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma drift_fixed (d : Law Z) (p : Z ∘ x=0) (q : Z ∘ z=0) : Z ∘ drift x z=0 := by
  have h : Z ((x ⋆₃ x)⁻¹)=0 := by
    rw [←one_div]
    exact fixDiv d d.one (by rw [dif_dot d,p,zero_dot,dot_zero,add_zero])
  rw [drift,dif_smul d,h,dif_cross d,p,q,zero_cross,cross_zero,add_zero,
     zero_smul,smul_zero,zero_add]

lemma frame (p : twin m t=Jacobi.opposite m (Axial.right t)) (d : Law Z)
    (a : Z ∘ o=0) (b : Z ∘ x=0) (c : Z ∘ z=0) (no : o≠0) (nx : x≠0) (i : Bool)
    (g : ℝ →+* E) :
    Offset.Form m g Z (Stretch.slide t i o) (Stretch.slide t (!i) x)
      (Stretch.slide t (!i) (drift x z)) := by
  have ne : (!i)≠i := by cases i <;> decide
  refine ⟨slide_nonzero _ _ no, slide_nonzero _ _ nx, affixed _ _ d a, affixed _ _ d b,
    affixed _ _ d (drift_fixed d b c), ?_, ?_, ?_⟩
  · apply zero g p
    intro j
    by_cases e : j=i
    · rw [e,otherSlide ne.symm,dot_zero]
    rw [otherSlide e,zero_dot]
  · apply zero g p
    intro j
    by_cases e : j=i
    · rw [e,otherSlide ne.symm,dot_zero]
    rw [otherSlide e,zero_dot]
  · apply zero g p
    intro j
    by_cases e : j=(!i)
    · rw [e,selfSlide,selfSlide,perpendicular]
    rw [otherSlide e,zero_dot]

end
end Three.SpinRates
