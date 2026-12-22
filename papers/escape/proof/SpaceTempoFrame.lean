import SpaceGravityFinal

/-! Physical time, logarithmic shape and a common acceleration scale. -/
namespace Three.SpaceTempo
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


/-- D is the physical derivative and H is the derivative with respect to log s. -/
structure Frame (D H : E → E) (r σ ρ W x c η : E) : Prop where
  law : Law H
  radius : r≠0
  changing : σ≠0
  active : x≠0
  chain : ∀ y,D y=σ*H y
  shape : H c=η
  rate : H η=2*η
  nz : η≠0
  scale : H r=r*ρ
  speed : H σ=σ*(W-2*ρ)
  weight : H x=(ρ-2*W-3)*x

def elapsed (D : E→E) (c L s : E) := D c/eta L s

def gravity (r s σ p : E) := p/(r^3*s^3*σ^2)

/-- The second logarithmic rate is defined without dividing by a velocity coordinate. -/
def stretch (H : E → E) (r σ : E) := 2*(H r/r)+H σ/σ

omit [CharZero E] in
lemma gravity_eq (i : r≠0) (j : s≠0) (k : σ≠0) :
    gravity r s σ p * (r^3*s^3*σ^2)=p :=
  div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ i) (pow_ne_zero _ j))
    (pow_ne_zero _ k))

omit [CharZero E] in
lemma normalized (i : r≠0) (j : s≠0) (k : σ≠0) (m : p≠0) (a : E) :
    r^3*σ^2*gravity r s σ p*SpaceGravity.scaled s p a=a := by
  unfold gravity SpaceGravity.scaled
  field_simp

end
end Three.SpaceTempo
