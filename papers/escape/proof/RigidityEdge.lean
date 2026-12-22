import RigidityTriple

/-! The logarithmic length derivative and the normalized squared speed of a single edge. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {a b p s G r f : E} {D : E → E} {q v : V E}


def radial (q v : V E) := (q ⋆₃ v)/(q ⋆₃ q)
def speed (q v : V E) := (v ⋆₃ v)/(q ⋆₃ q)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma radial_mul (h : q ⋆₃ q≠0) (v : V E) :
    radial q v*(q ⋆₃ q)=q ⋆₃ v := div_mul_cancel₀ _ h

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma speed_mul (h : q ⋆₃ q≠0) (v : V E) :
    speed q v*(q ⋆₃ q)=v ⋆₃ v := div_mul_cancel₀ _ h

lemma bound (h : q ⋆₃ q≠0) (v : V E) : (radial q v)^2≤speed q v := by
  have k := nn (q ×₃ v)
  rw [cross_sq,←radial_mul h v,←speed_mul h v] at k
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero h)).mp
  linarith only [k]

lemma scale_rate (h : q ⋆₃ q≠0) (d : Law D) (e : D ∘ q=v)
    (z : q ⋆₃ q=r^2) : D r=radial q v*r := by
  have i := congrArg D z
  rw [dif_sq d,e,Umbilic.two d,←radial_mul h,z] at i
  apply mul_left_cancel₀ (show r≠0 from fun t => h (by rw [z,t,zero_pow (by decide : 2≠0)]))
  linear_combination -i/2

lemma inverse_rate (h : q ⋆₃ q≠0) (d : Law D) (e : D ∘ q=v)
    (z : q ⋆₃ q=r^2) (g : D G=0) (j : f*r^3=G) (t : r≠0) :
    D f= -(3*radial q v)*f := by
  have i := congrArg D j
  rw [prodD d,Umbilic.three d,scale_rate h d e z,g] at i
  apply mul_right_cancel₀ (pow_ne_zero 3 t)
  linear_combination i

end
end Three.Rigidity
