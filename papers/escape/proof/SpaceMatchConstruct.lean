import SpaceMatchStart

/-! The equations for K and L use a single common denominator. -/
namespace Three.SpaceMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceLead
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


lemma rows (b : Start g₀ η c A C M N n c₀ A₀ C₀)
    (d : 2*A*f=N+C*c) (v : 2*A*q=H (N+C*c)+C*η-3*(N+C*c)) :
    ∃ K L,at0 g₀ K (-1) ∧ at0 g₀ L (-1) ∧
      η*K=A*(1-c^2)+2*(N+C*c)*f ∧
      η*L= -3*A*(1-c^2)+2*(N+C*c)*q+H A*(1-c^2)+2*η*(M-c*A) := by
  let K:=((N+C*c)^2+A^2*(1-c^2))/η/A
  have z:=b.nz
  have y:=(b.plus.read b.toStep).ne b.sum
  have k:η*K=A*(1-c^2)+2*(N+C*c)*f:=by
    unfold K
    field_simp
    linear_combination -(N+C*c)*d
  refine ⟨K,low H η c A C M N K,high b,low_read b (high b),k,?_⟩
  unfold low
  have h : η*((N+C*c)*(H (N+C*c)/η+C)/A) =
      2*(N+C*c)*q+3*((N+C*c)^2/A) := by
    field_simp
    linear_combination -(N+C*c)*v
  have t : (N+C*c)^2/A=2*(N+C*c)*f:=by
    rw [div_eq_iff y]
    linear_combination -(N+C*c)*d
  rw [t] at h
  have a:η*(H A/η)=H A:=by field_simp
  linear_combination -3*k+h+(1-c^2)*a

end
end Three.SpaceMatch
