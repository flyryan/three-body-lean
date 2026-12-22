import SpaceAngleConstant

/-! A fixed unequal positive ratio forces a straight triangle, also for spatial velocities. -/
namespace Three.SpaceAngle
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds SpaceTempo
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


open RatioNewton

theorem straight (m₀ : Edges D k u v r l w X Y V₁ V₂)
    (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : 0<L) (ne : L≠1)
    (hl' : D L=0) (g₀ : l=L*r) (t : 0<w/r) : X ×₃ Y=0 := by
  have n:=hl.ne'
  have o:=m₀.motion n g₀ hl'
  have a:=m₀.cosines n g₀
  have d : L^2-1≠0 := by
    rw [show L^2-1=(L-1)*(L+1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr ne) (by positivity)
  obtain ⟨k₀,u₀,v₀⟩:=m₀.constant
  have p : Parameters D k u v L :=
    ⟨k₀,u₀,v₀,hl',n,d,by unfold lead;positivity⟩
  have z:=constant p o (by positivity) a t.ne'
  have e:=SpaceFixed.straight hk hu hv hl ne k₀ u₀ v₀ hl' o t a z
  have h : (X ×₃ Y) ⋆₃ (X ×₃ Y)=0 := by
    rw [cross_sq,m₀.xx,m₀.yy,g₀]
    unfold angle at e
    have :=m₀.rx
    field_simp at e
    linear_combination e
  by_contra q
  exact (Umbilic.pos q).ne' h

end
end Three.SpaceAngle
