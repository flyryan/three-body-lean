import SpaceChartFinal

/-! After rescaling the force, a cubic in the shape gives zero first correction. -/
namespace Three.SpaceGravity
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead RatioForces
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


/-- Apply after adding or subtracting the corresponding two coefficients. -/
def scaled (s m a : E) := s^3*a/m

def skew (L : E) := (L^2-1)/(2*L)

omit [CharZero E] in
lemma cubic (g : Clock H s) (a₁ : H a=0) (b₁ : H b=0) (l : H L=0)
    (n : L≠0) (t : r=a+s^3*b) : Lead g (eta L s) r a 0 := by
  have k:=((at0.const g (g.law.neg L |>.trans (by rw [l,neg_zero]))).mul
    (at0.origin g)).mul (at0.const g b₁)
  refine ⟨a₁,-L*s*b,by simpa only [mul_zero,zero_mul] using k,?_⟩
  rw [t,eta]
  field_simp

omit [CharZero E] in
lemma quotient (g : Clock H s) (x₀ : H x=0) (v₀ : H y=0) (l : y≠0) :
    H (x/y)=0 := by
  rw [div_eq_mul_inv,prodD g.law,LineResidue.inv g.law l,x₀,v₀]
  ring

lemma shape (g : Clock H s) (p : Parameters H k u v L)
    (t : s^2+2*L*c=1+L^2) : Lead g (eta L s) c (center L) (1/2) := by
  have t₀:H 2=0:=by rw [show (2:E)=1+1 by norm_num,g.law.add,g.law.one,zero_add]
  have n:=p.nz
  refine ⟨quotient g ?_ ?_ (mul_ne_zero (by norm_num) n),1/2,at0.const g ?_,?_⟩
  · rw [pow_two,g.law.add,prodD g.law,g.law.one,p.ratio];ring
  · rw [prodD g.law,t₀,p.ratio];ring
  · exact quotient g g.law.one t₀ (by norm_num)
  · rw [center,eta]
    field_simp
    linear_combination t

end
end Three.SpaceGravity
