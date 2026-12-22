import IsoCartesianFinal

/-! The three relative velocities of an equilateral motion have no component normal to the triangle. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


structure Shape (X Y U W : V E) : Prop where
  nx : X ⋆₃ X≠0
  yy : Y ⋆₃ Y=X ⋆₃ X
  xy : X ⋆₃ Y= -(X ⋆₃ X)/2
  ww : W ⋆₃ W=U ⋆₃ U
  uw : U ⋆₃ W= -(U ⋆₃ U)/2
  yw : Y ⋆₃ W=X ⋆₃ U
  xw : X ⋆₃ W= -(X ⋆₃ U)-(Y ⋆₃ U)

variable [CharZero E] (s : Shape X Y U W)
include s

lemma Shape.gram (Z : V E) :
    ((X ×₃ Y) ⋆₃ Z)^2=
    (X ×₃ Y ⋆₃ (X ×₃ Y))*(Z ⋆₃ Z) -
    (X ⋆₃ X)*((X ⋆₃ Z)^2+(Y ⋆₃ Z)^2+(X ⋆₃ Z)*(Y ⋆₃ Z)) := by
  rw [sq,Umbilic.Pole.gram,dot_comm Y X,s.yy,s.xy]
  ring

lemma Shape.planes :
    ((X ×₃ Y) ⋆₃ U)^2=((X ×₃ Y) ⋆₃ W)^2 ∧
    ((X ×₃ Y) ⋆₃ (U+W))^2=((X ×₃ Y) ⋆₃ U)^2 := by
  constructor
  · rw [s.gram,s.gram,s.ww,s.xw,s.yw]
    ring
  rw [s.gram,s.gram,add_dot,dot_add,dot_add,dot_add,dot_add,dot_comm W U,
    s.ww,s.uw,s.xw,s.yw]
  ring

omit s in
lemma both {a b : E} (h : a^2=b^2) (g : (a+b)^2=a^2) : a=0 ∧ b=0 := by
  have p : a=0 ∨ b=0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
    · left
      rw [e] at g ⊢
      apply sq_eq_zero_iff.mp
      linear_combination g / 3
    left
    rw [e,neg_add_cancel,zero_pow (by decide : 2≠0)] at g
    exact sq_eq_zero_iff.mp (by rw [e,←g])
  rcases p with e|e
  · exact ⟨e,sq_eq_zero_iff.mp (h.symm.trans (by rw [e];ring))⟩
  exact ⟨sq_eq_zero_iff.mp (h.trans (by rw [e];ring)),e⟩

lemma Shape.tangent : (X ×₃ Y) ⋆₃ U=0 ∧ (X ×₃ Y) ⋆₃ W=0 := by
  obtain ⟨p,q⟩:=s.planes
  rw [dot_add] at q
  exact both p q

end
end Three.EqualFrame
