import SpaceFixedConstants

/-! The constant-angle branch needs no assumption about the plane of motion. -/
namespace Three.SpaceFixed
noncomputable section
open Three RatioMotion RatioForces RatioLocal SpaceSpeeds
variable {E : Type} [Field E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


theorem straight [LinearOrder E] [IsStrictOrderedRing E]
    (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L) (l : L≠1)
    (k₀ : D k=0) (u₀ : D u=0) (v₀ : D v=0) (l₀ : D L=0)
    (m : RatioMotion.Motion D X Y U P (aa k u v s) (bb v L s) (ee u L s) (dd k u v L s) r c)
    (z : 0<s) (t : s^2+2*L*c=1+L^2) (g : D c=0) : 1-c^2=0 := by
  have d : L^2-1≠0 := by
    rw [show L^2-1=(L-1)*(L+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr l) (by positivity)
  have p : Parameters D k u v L :=
    ⟨k₀,u₀,v₀,l₀,hl.ne',d,by unfold lead;positivity⟩
  obtain ⟨i,j,h,f⟩:=fixed p m.law t z.ne' g
  obtain ⟨a,b⟩:=SpaceSpeeds.pair m g i j h f
  by_contra n
  have z₁:=nonsingular (sine m n) (RatioRigid.impossible hk hu hv hl l z.ne' t)
  obtain ⟨u,w⟩:=stop m.size z₁ a b
  exact (determinant hk hu hv hl z).ne' (force_rank m n (perpendicular m g u w))

end
end Three.SpaceFixed
