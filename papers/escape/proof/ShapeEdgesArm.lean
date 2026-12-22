import ShapeMatrixFinal

/-! One constant linear change for positions and both derivatives. -/
namespace Three.ShapeEdges
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


def arm (b h L : E) (X Y : V E) := L⁻¹ • (h • Y-b • X)

def theta (b h L r : E) (X Y : V E) := (X ⋆₃ arm b h L X Y)/r^2

omit [CharZero E] in
lemma rate (m : Law D) (hL : D L=0) (hb : D b=0) (hh : D h=0) :
    D ∘ arm b h L X Y = arm b h L (D ∘ X) (D ∘ Y) := by
  funext i
  simp only [Function.comp_apply,arm,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    prodD m,Umbilic.killInv m hL,m.sub,hb,hh,zero_mul,zero_add]

omit [CharZero E] in
lemma left (r₀ : r≠0) (l₀ : l≠0) (w₀ : w≠0) (L₀ : L≠0) (h₀ : h≠0) (hb : h=1+b) :
    r^3 • acc k u v r l w X Y =
    leftX k u v b h (h*w/r) (l/r) • X + leftY v h L (h*w/r) (l/r) • arm b h L X Y := by
  funext i
  simp only [acc,leftX,leftY,upperMass,arm,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  field_simp
  rw [hb]
  ring

omit [CharZero E] in
lemma right (r₀ : r≠0) (l₀ : l≠0) (w₀ : w≠0) (L₀ : L≠0) (h₀ : h≠0) (hb : h=1+b) :
    r^3 • arm b h L (acc k u v r l w X Y) (acc k v u l r w Y X) =
    rightX k u v b h L (h*w/r) (l/r) • X + rightY u v k b h (h*w/r) (l/r) • arm b h L X Y := by
  funext i
  simp only [acc,rightX,rightY,lowerMass,arm,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  field_simp
  rw [hb]
  ring

end
end Three.ShapeEdges
