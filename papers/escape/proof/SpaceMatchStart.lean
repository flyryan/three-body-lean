import SpaceLeadFinal

/-! Leading values of the two angular coefficients. -/
namespace Three.SpaceMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


def shift (H : E → E) (η c A C N : E) :=
  (H (N+C*c)+C*η-3*(N+C*c))/(2*A)

structure Match (g : Clock H s) (n α β γ θ K L f q : E) : Prop where
  slope : at0 g f (n/2)
  shift : at0 g q (-3*(n/2))
  alpha : at0 g α 0
  beta : at0 g β 3
  gamma : at0 g γ (-1)
  theta : at0 g θ 0
  high : at0 g K (-1)
  low : at0 g L (-1)

omit [CharZero E] in
lemma neg (b : at0 g₀ a c) : at0 g₀ (-a) (-c) := by
  simpa only [zero_sub] using (at0.const g₀ g₀.law.zero).sub b

lemma spin (b : Start g₀ η c A C M N n c₀ A₀ C₀) :
    at0 g₀ ((N+C*c)/(2*A)) (n/2) ∧
    at0 g₀ (shift H η c A C N) (-3*(n/2)) ∧
    at0 g₀ ((C*(1-c^2)+(N+C*c)*c)/2) (n/2) := by
  have j:=b.toStep
  have t:at0 g₀ 2 2:=by simpa using at0.nat g₀ 2
  have k:at0 g₀ 3 3:=by simpa using at0.nat g₀ 3
  have c₁:=b.minus.read j
  have δ:=b.delta.read j
  have den:=t.mul (b.plus.read j)
  have nz:=b.sum
  have h:2*A₀≠0:=mul_ne_zero (by norm_num) nz
  refine ⟨?_,?_,?_⟩
  · convert δ.div den h using 1
    field_simp
  · unfold shift
    convert ((δ.diff.add (c₁.mul b.rate)).sub (k.mul δ)).div den h using 1
    field_simp
    ring
  · have d:=b.angle.read j
    have i:=(at0.const g₀ g₀.law.one).sub (d.pow 2)
    convert ((c₁.mul i).add (δ.mul d)).div t (by norm_num) using 1
    rw [b.gap]
    linear_combination -n/2*b.balance

end
end Three.SpaceMatch
