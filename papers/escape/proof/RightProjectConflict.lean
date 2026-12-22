import RightMinusFinal

/-! The specialized system at radial rate one has no projective solution. -/
namespace Three.RightProject
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


lemma exclude [CharZero E] (z : 21*t+3*w-5*x=0)
    (i : a= -2*w-4*t+x)
    (j : b=16*t^2-2*w^2-2*t*w-6*t*x)
    (k : c= -2*(w+t)*x)
    (i₁ : d= -a*w-2*b-2*t*a+c)
    (j₁ : e=16*t^2*a-a*t*x-6*t*c-4*w*b-2*t*b)
    (k₁ : f=(t*a-2*b)*x-2*(w+t)*c)
    (u : 15*t*a+3*b-3*a*w+a*x-5*c=0)
    (v : 15*t*d+12*t*a^2+3*e-3*d*w-6*a*b+d*x+2*a*c-5*f=0) :
    t=0 ∧ w=0 := by
  have l : x=(21*t+3*w)/5:=by linear_combination -z/5
  subst d e f
  subst a b c
  subst x
  have b : t^4=0:=by
    linear_combination (98*w^2+225*w*t+228*t^2)/2580*u+(14*w+23*t)/2580*v
  have h:=eq_zero_of_pow_eq_zero b
  subst t
  refine ⟨rfl,?_⟩
  apply eq_zero_of_pow_eq_zero (n:=2)
  linear_combination 25*u/84

end
end Three.RightProject
