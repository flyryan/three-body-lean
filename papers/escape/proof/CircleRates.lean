import CircleMixed

/-! Three edge readings detect every horizontal displacement at a triangle. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}


def rates (Q W : Idx → E) : V E :=
  ![Rigidity.work Q W .x,Rigidity.work Q W .y,Rigidity.work Q W .z]

def constrained (g : ℝ →+* E) (Q : Idx → E) : Prop :=
  ∀ X Y W, Moves g Q X → Moves g Q Y → Moves g Q W →
    (rates Q X ×₃ rates Q Y) ⋆₃ rates Q W=0

lemma entry (Q X : Idx → E) (i : Edge) :
    rates Q X (Jacobi.index i)=B i Q ⋆₃ B i X := by cases i <;> rfl

lemma rates_equal (Q X Y : Idx → E) :
    rates Q X=rates Q Y ↔ ∀ i, B i Q ⋆₃ B i X=B i Q ⋆₃ B i Y := by
  constructor
  · intro e i
    rw [←entry,←entry,e]
  intro e
  funext j
  fin_cases j
  · exact e .x
  · exact e .y
  exact e .z

lemma rates_zero : rates Q X=0 ↔ ∀ i, B i Q ⋆₃ B i X=0 := by
  refine ⟨fun x i => ?_,fun t => ?_⟩
  · rw [←entry,x]
    rfl
  funext j
  fin_cases j
  · exact t .x
  · exact t .y
  exact t .z

lemma rates_scale (Q X : Idx → E) (a : E) : rates Q (a • X)=a • rates Q X := by
  have z (i) : B i (a • X)=a • B i X := Axial.scale a i false X
  funext j
  fin_cases j <;> simp [rates,Rigidity.work,z,dot_mul]

lemma rates_sum (Q X Y : Idx → E) : rates Q (X+Y)=rates Q X+rates Q Y := by
  have z (i) : B i (X+Y)=B i X+B i Y := Axial.add i false X Y
  funext j
  fin_cases j <;> simp [rates,Rigidity.work,z,dot_add]

lemma rates_sub (Q X Y : Idx → E) : rates Q (X-Y)=rates Q X-rates Q Y := by
  rw [sub_eq_add_neg,←neg_one_smul E Y,rates_sum,rates_scale,neg_one_smul,sub_eq_add_neg]

lemma determined [LinearOrder E] [IsStrictOrderedRing E] (q : Ruler.x Q ×₃ Ruler.y Q≠0)
    (x : Sphere.spin m g Q X=0) (y : Sphere.spin m g Q Y=0)
    (l : rates Q X=rates Q Y) : X=Y := by
  apply sub_eq_zero.mp
  apply stationary (m:=m) (g:=g) q
  · rw [spinSub,x,y,sub_zero]
  exact rates_zero.mp (by rw [rates_sub,l,sub_self])

end
end Three.Circle
