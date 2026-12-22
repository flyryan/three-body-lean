import RigidityEdge

/-! The scalar rate equations follow by differentiating the two edge pairings. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b p s G r f : E} {D : E → E} {q v : V E}


omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma radial_derivative (h : q ⋆₃ q≠0) (d : Law D) (e : D ∘ q=v)
    (j : D ∘ v=a • q+b • v) :
    D (radial q v)=speed q v-2*(radial q v)^2+a+b*radial q v := by
  have u := congrArg D (radial_mul h v)
  rw [prodD d,dif_sq d,dif_dot d,e,j,dot_add,dot_mul,dot_mul,←radial_mul h v,
    ←speed_mul h v] at u
  apply mul_right_cancel₀ h
  linear_combination u

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma speed_derivative (h : q ⋆₃ q≠0) (d : Law D) (e : D ∘ q=v)
    (j : D ∘ v=a • q+b • v) :
    D (speed q v)=2*a*radial q v+2*b*speed q v-2*radial q v*speed q v := by
  have u := congrArg D (speed_mul h v)
  rw [prodD d,dif_sq d,dif_sq d,e,j,dot_add,dot_mul,dot_mul,dot_comm v q,
    ←radial_mul h v,←speed_mul h v] at u
  apply mul_right_cancel₀ h
  linear_combination u

lemma single_edge (d : Law D) (e : D ∘ q=v) (j : D ∘ v=a • q+b • v)
    (z : q ⋆₃ q=r^2) (g : D G=0) (k : f*r^3=G) (t : r≠0)
    (n : f≠0) (u : D f=p+s*f) :
    Rate D a b p s (radial q v) (speed q v) f := by
  have h : q ⋆₃ q≠0 := z.trans_ne (pow_ne_zero _ t)
  exact ⟨n,bound h v,radial_derivative h d e j,speed_derivative h d e j,
    inverse_rate h d e z g k t,u⟩

end
end Three.Rigidity
