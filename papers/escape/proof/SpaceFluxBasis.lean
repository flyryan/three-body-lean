import SpaceTempoFinal

/-! Use one normalization for both accelerations and one for both kinetic products. -/
namespace Three.SpaceFlux
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds SpaceTempo
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


structure Scale (r σ x a b e d A C M N : E) : Prop where
  plus : b+e=r^3*σ^2*x*A
  minus : b-e=r^3*σ^2*x*C
  sum : a+d=r^3*σ^2*x*M
  gap : a-d=r^3*σ^2*x*N

def kinetic (r σ y : E) := y/(r^2*σ^2)

def angular (r σ y : E) := y/(r^2*σ)

omit [CharZero E] in
lemma lifted (hr : r≠0) (hs : s≠0) (ht : σ≠0) (hm : m≠0) (a b e d : E) :
    Scale r σ (gravity r s σ m) a b e d (SpaceGravity.scaled s m (b+e))
      (SpaceGravity.scaled s m (b-e)) (SpaceGravity.scaled s m (a+d))
      (SpaceGravity.scaled s m (a-d)) :=
  ⟨(normalized hr hs ht hm _).symm,(normalized hr hs ht hm _).symm,
    (normalized hr hs ht hm _).symm,(normalized hr hs ht hm _).symm⟩

variable (i₀ : SpaceTempo.Frame D H r σ ρ W x c η)
include i₀

omit [CharZero E] in
lemma time_r : D r=σ*r*ρ := by rw [i₀.chain,i₀.scale,mul_assoc]

omit [CharZero E] in
lemma time_c : D c=σ*η := by rw [i₀.chain,i₀.shape]

omit [CharZero E] in
lemma time_rr : D (D r)=σ^2*r*(H ρ+W*ρ-ρ^2) := by
  rw [time_r i₀,i₀.chain,prodD i₀.law,prodD i₀.law σ,i₀.speed,i₀.scale]
  ring

omit [CharZero E] in
lemma time_cc : D (D c)=σ^2*η*(W-2*ρ+2) := by
  rw [time_c i₀,i₀.chain,prodD i₀.law,i₀.speed,i₀.rate]
  ring

end
end Three.SpaceFlux
