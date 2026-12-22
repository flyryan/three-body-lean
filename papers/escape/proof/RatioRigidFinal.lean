import RatioRigidMass

/-! A persistent unequal ratio in a plane implies an identically straight triangle. -/
namespace Three.RatioRigid
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


theorem straight (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L) (l : L≠1)
    (k₀ : D k=0) (u₀ : D u=0) (v₀ : D v=0) (l₀ : D L=0)
    (m : RatioMotion.Motion D X Y U P (aa k u v s) (bb v L s) (ee u L s) (dd k u v L s) r c)
    (z : s≠0) (t : s^2+2*L*c=1+L^2)
    (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0) : 1-c^2=0 := by
  have d : L^2-1≠0 := by
    rw [show L^2-1=(L-1)*(L+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr l) (by positivity)
  have p : Parameters D k u v L :=
    ⟨k₀,u₀,v₀,l₀,hl.ne',d,by unfold lead;positivity⟩
  have e:=RatioForces.fixed p m z t f j
  by_contra n
  exact impossible hk hu hv hl l z t (sum m f j n e) (split m f j n e)

end
end Three.RatioRigid
