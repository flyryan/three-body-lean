import SpaceFluxBasis

/-! Differentiating the common weights also checks the factors of two. -/
namespace Three.SpaceFlux
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds SpaceTempo
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


variable (i₀ : SpaceTempo.Frame D H r σ ρ W x c η)
include i₀

omit [CharZero E] in
lemma kin_eq (v : E) : v=r^2*σ^2*kinetic r σ v :=
  (mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ i₀.radius) (pow_ne_zero _ i₀.changing))).symm

omit [CharZero E] in
lemma ang_eq (v : E) : v=r^2*σ*angular r σ v :=
  (mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero _ i₀.radius) i₀.changing)).symm

omit [CharZero E] in
lemma kin_rate (u : v=r^2*σ^2*U) :
    D v=r^2*σ^3*(H U+2*(W-ρ)*U) := by
  rw [u,i₀.chain,prodD i₀.law,prodD i₀.law (r^2),pow_two r,pow_two σ,
    prodD i₀.law r,prodD i₀.law σ,i₀.scale,i₀.speed]
  ring

omit [CharZero E] in
lemma ang_rate (u : v=r^2*σ*j) :
    D v=r^2*σ^2*(H j+W*j) := by
  rw [u,i₀.chain,prodD i₀.law,prodD i₀.law (r^2),pow_two r,prodD i₀.law r,
    i₀.scale,i₀.speed]
  ring

omit [CharZero E] in
lemma force_rate (u : v=r^3*σ^2*x*δ) :
    D v=r^3*σ^3*x*(H δ-3*δ) := by
  rw [u,i₀.chain,prodD i₀.law,prodD i₀.law (r^3*σ^2),prodD i₀.law (r^3),
    powerD i₀.law r,powerD i₀.law σ,i₀.scale,i₀.speed,i₀.weight]
  norm_num
  ring

end
end Three.SpaceFlux
