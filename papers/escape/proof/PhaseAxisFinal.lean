import PhaseAxisTangent

/-! The projected direction solves a first order rotation equation after constant rescaling. -/
namespace Three.PhaseAxis
noncomputable section
open ZPlane LogPole LinePole IsoRatio 
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}


variable (m : Axis F X U x u s)
include m

omit [CharZero E] in
theorem Axis.project (i : Fin 3) : F (X i/x)= -slip X U x u i/x^2 := by
  have h : F (X i)=U i:=congrFun m.step _
  rw [quotient m.law m.nx,h,m.speed,slip]
  field_simp [m.nx]
  ring

theorem Axis.companion (i : Fin 3) :
    F (slip X U x u i)=spin X U/x^2*(X i/x) := by
  have h : F (X i)=U i:=congrFun m.step _
  have t : F (U i)=s*X i:=congrFun m.force _
  rw [slip,m.law.sub,prodD m.law,prodD m.law,h,t,m.speed,m.acceleration]
  field_simp [m.nx]
  ring

theorem Axis.still (g : X ×₃ U=0) (l : Law W)
    (k : ∀ r,F r=0 → W r=0) (h : W x=0) : W ∘ X=0 := by
  have n : X ⋆₃ X≠0:=m.length.trans_ne (pow_ne_zero _ m.nx)
  obtain ⟨a,q⟩:=Symmetry.Gram.Coordinates.proportional g n
  have w : IsoAxes.Axis F X U a s:=⟨m.law,n,q,m.step,m.force⟩
  apply w.fixed l k
  rw [m.length,powerD l,h,mul_zero]

end
end Three.PhaseAxis
