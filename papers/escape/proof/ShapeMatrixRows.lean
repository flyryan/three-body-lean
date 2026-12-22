import ShapeRadicalFinal

/-! The acceleration coefficients in two arms after moving the second vertex. -/
namespace Three.ShapeMatrix
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


def upperMass (h v : E) := h^2*v
def lowerMass (h b u v : E) := h^2*(h*u+b*v)

def leftX (k u v b h s z : E) :=
  -upperMass h v/s^3+(-(k+u))+(-(b*v/h))/z^3

def leftY (v h L s z : E) :=
  upperMass h v*L/s^3+0+(-(L*v/h))/z^3

def rightX (k u v b h L s z : E) :=
  (lowerMass h b u v/L)/s^3+(b*k-u)/L+(-(b*(k+v/h)/L))/z^3

def rightY (u v k b h s z : E) :=
  -lowerMass h b u v/s^3+0+(-(k+v/h))/z^3

structure Fixed (D : E→E) (k u v b h L : E) : Prop where
  ck : D k=0
  cu : D u=0
  cv : D v=0
  cb : D b=0
  ch : D h=0
  cL : D L=0

omit [CharZero E] in
lemma Fixed.transport (o : Fixed D k u v b h L) (c s : E) :
    Fixed (logD D c L s) k u v b h L := by
  constructor <;> simp only [logD,cosine,o.ck,o.cu,o.cv,o.cb,o.ch,o.cL,mul_zero]

omit [CharZero E] in
lemma Fixed.masses (o : Fixed D k u v b h L) (m : Law D) :
    D (lowerMass h b u v)=0 ∧ D (upperMass h v)=0 := by
  constructor <;> simp only [lowerMass,upperMass,pow_two,prodD m,m.add,o.ch,o.cu,o.cv,o.cb,
    zero_mul,mul_zero,add_zero]

end
end Three.ShapeMatrix
