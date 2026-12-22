import CircleNormal

/-! Orthogonal projection onto the two-dimensional space of permitted vertical velocity changes. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}


def normal (m : Data) (g : ℝ →+* E) (Q R : Idx → E) :=
  ∀ X, allowed m g Q X → Oval.weight m g R X=0

structure Split (m : Data) (g : ℝ →+* E) (Q U R H : Idx → E) : Prop where
  sum : U=R+H
  tangent : allowed m g Q H
  perpendicular : normal m g Q R

lemma perpendicular_pair (x : Oval.weight m g R X=0) (y : Oval.weight m g R Y=0)
    (l : W=a • X+b • Y) : Oval.weight m g R W=0 := by
  rw [l,Oval.sym,Oval.lin,Oval.coeff,Oval.coeff,Oval.sym m g X,Oval.sym m g Y,
    x,y,mul_zero,mul_zero,add_zero]

lemma vanish [LinearOrder E] [IsStrictOrderedRing E] (n : normal m g Q R)
    (l : allowed m g Q R) : R=0 := by
  by_contra r
  exact (Oval.positive m g r).ne' (n R l)

lemma reject [LinearOrder E] [IsStrictOrderedRing E] (m : Data) (g : ℝ →+* E)
    (x : X≠0) (Y : Idx → E) :
    ∃ t : E, Oval.weight m g (Y-t • X) X=0 := by
  refine ⟨Oval.weight m g Y X/Oval.weight m g X X,?_⟩
  rw [minus,Oval.coeff,div_mul_cancel₀ _ (Oval.positive m g x).ne',sub_self]

lemma project [LinearOrder E] [IsStrictOrderedRing E] (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (b : narrow m g Q) (x : allowed m g Q X) (y : allowed m g Q Y)
    (u : X≠0) (j : ∀ a : E, Y≠a • X) (o : Oval.weight m g U X=0) :
    ∃ R H, Split m g Q U R H := by
  obtain ⟨t,l⟩ := reject m g u Y
  have z := y.sub (x.scale t)
  have k (a : E) : Y-t • X≠a • X := by
    intro e
    exact j (a+t) (by rw [sub_eq_iff_eq_add.mp e,add_smul])
  obtain ⟨a,v⟩ := reject m g (sub_ne_zero.mpr (j t)) U
  refine ⟨_,_,(sub_add_cancel U (a • (Y-t • X))).symm,z.scale a,?_⟩
  intro W h
  obtain ⟨c,d,e⟩ := pair n b x.2 z.2 x.1 z.1 u k h.2 h.1
  exact perpendicular_pair (by rw [minus,Oval.coeff,l,o,mul_zero,sub_zero]) v e

end
end Three.Circle
