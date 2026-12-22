import RatioForcesClock

/-! For unequal constant side ratio the angle cannot change in a fixed plane. -/
namespace Three.RatioForces
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioMotion
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E} {g : Clock D s}


theorem fixed (p : Parameters D k u v L)
    (m : RatioMotion.Motion D X Y U P (aa k u v s) (bb v L s) (ee u L s) (dd k u v L s) r c)
    (z : s≠0) (t : s^2+2*L*c=1+L^2)
    (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0) : D c=0 := by
  by_contra n
  have g:=p.axis m.law t n z
  exact m.exclusion f j n (p.change g) ((p.transfer s c).limits g t)

end
end Three.RatioForces
