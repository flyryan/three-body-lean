import RatioRadialFinal

/-! Newton equations in an equal-length pair of coordinates with an arbitrary force matrix. -/
namespace Three.RatioMotion
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioRadial
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E}


structure Motion (D : E→E) (X Y U P : V E) (a b e d r c : E) : Prop where
  law : Law D
  size : r≠0
  u : D ∘ X=U
  v : D ∘ Y=P
  left : r^3 • (D ∘ U)=a • X+b • Y
  right : r^3 • (D ∘ P)=e • X+d • Y
  xx : X ⋆₃ X=r^2
  yy : Y ⋆₃ Y=r^2
  xy : X ⋆₃ Y=r^2*c

def impulse (X Y U P : V E) := (X ⋆₃ P-Y ⋆₃ U)/2

omit [CharZero E] in
lemma dot (f : Law D) (x y : V E) : D (x ⋆₃ y) = (D ∘ x) ⋆₃ y + x ⋆₃ (D ∘ y) :=
  f.dot3d x y

lemma Motion.xu (m : Motion D X Y U P a b e d r c) : X ⋆₃ U=r*D r := by
  have i:=congrArg D m.xx
  rw [dot m.law,m.u,dot_comm U,pow_two,prodD m.law] at i
  linear_combination i/2

lemma Motion.yp (m : Motion D X Y U P a b e d r c) : Y ⋆₃ P=r*D r := by
  have i:=congrArg D m.yy
  rw [dot m.law,m.v,dot_comm P,pow_two,prodD m.law] at i
  linear_combination i/2

omit [CharZero E] in
lemma Motion.mix (m : Motion D X Y U P a b e d r c) :
    X ⋆₃ P+Y ⋆₃ U=2*c*r*D r+r^2*D c := by
  have i:=congrArg D m.xy
  rw [dot m.law,m.u,m.v,dot_comm U,prodD m.law,pow_two,prodD m.law] at i
  linear_combination i

lemma Motion.xp (m : Motion D X Y U P a b e d r c) :
    X ⋆₃ P=c*r*D r+r^2*D c/2+impulse X Y U P := by
  unfold impulse
  linear_combination m.mix/2

lemma Motion.yu (m : Motion D X Y U P a b e d r c) :
    Y ⋆₃ U=c*r*D r+r^2*D c/2-impulse X Y U P := by
  unfold impulse
  linear_combination m.mix/2

end
end Three.RatioMotion
