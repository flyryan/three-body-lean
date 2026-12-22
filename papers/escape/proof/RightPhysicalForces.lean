import RightPhysicalUnits

/-! The acceleration matrix with the common multiplier removed. -/
namespace Three.RightPhysical
noncomputable section
open Three RatioLocal SpaceRows RatioMotion RatioNewton RightGram
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z α β γ δ θ η σ ρ : E}
  {X Y V₁ V₂ : V E}


def left (t z b d : E) := -(t^3*(1-b+d+b/z^3))
def mix (t z b : E) := b*(t^3/z^3-1)
def cross (t z d : E) := d*t^3*(1/z^3-1)
def right (t z d : E) := -1-d*t^3/z^3

omit [CharZero E] in
lemma force₁ (s₀ : σ≠0) (m₀ : k+v≠0) (r₀ : r≠0) (l₀ : l≠0) (w₀ : w≠0) :
    acc k u v r l w X Y=σ^2 • SpaceTempo.gravity r (l/r) σ (k+v) •
      (left (l/r) (w/r) (v/(k+v)) (u/(k+v)) • X+
      mix (l/r) (w/r) (v/(k+v)) • Y) := by
  funext i
  simp only [acc,left,mix,SpaceTempo.gravity,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

omit [CharZero E] in
lemma force₂ (s₀ : σ≠0) (m₀ : k+v≠0) (r₀ : r≠0) (l₀ : l≠0) (w₀ : w≠0) :
    acc k v u l r w Y X=σ^2 • SpaceTempo.gravity r (l/r) σ (k+v) •
      (cross (l/r) (w/r) (u/(k+v)) • X+
      right (l/r) (w/r) (u/(k+v)) • Y) := by
  funext i
  simp only [acc,cross,right,SpaceTempo.gravity,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end
end Three.RightPhysical
