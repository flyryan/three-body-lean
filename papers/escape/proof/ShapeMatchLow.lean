import ShapeMatchHigh

/-! The constant part of the same mixed equation also has residue minus one. -/
namespace Three.ShapeMatch
noncomputable section
open Three RatioLocal SpaceRows SpaceForm ShapeRoot
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ : E}


def low (H : E → E) (η c A C M N K : E) :=
  -3*K+(N+C*c)*(H (N+C*c)/η+C)/A+(H A/η)*(1-c^2)+2*(M-c*A)

lemma low_read (z₀ : Start g₀ η c A C M N n c₀ A₀ C₀) (h : At g₀ K (-1)) :
    At g₀ (low H η c A C M N K) (-1) := by
  have j:=z₀.toStep
  have a:=z₀.plus.read j
  have i:=z₀.angle.read j
  have t:At g₀ 2 2:=by simpa using At.nat g₀ 2
  have y:At g₀ (-3) (-3):=by
    simpa using (At.const g₀ g₀.law.zero).sub (At.nat g₀ 3)
  have b:=((z₀.delta.read j).mul ((z₀.delta.rate j).add (z₀.minus.read j))).div a z₀.sum
  have v:=(z₀.plus.rate j).mul ((At.const g₀ g₀.law.one).sub (i.pow 2))
  have m:=(y.mul h).add b
  have r:=(m.add v).add (t.mul (z₀.trace.sub (i.mul a)))
  unfold low
  convert r using 1
  rw [mul_comm n A₀,mul_assoc A₀,mul_div_cancel_left₀ _ z₀.sum]
  linear_combination 2*z₀.balance

end
end Three.ShapeMatch
