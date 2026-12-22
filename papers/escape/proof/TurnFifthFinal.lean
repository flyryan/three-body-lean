import TurnFifthRead

/-! The explicit coefficients for each physical choice of rotation. -/
namespace Three.TurnFifth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnZero TurnRoots TurnDiff TurnFlat
variable {i j l k d f : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h) (n : w∉P.S)
open TurnStart
include v


omit v [CharZero E] in
lemma mass_scale (r : e*(γ-1)=8) : e≠0 ∧ γ=8/e+1 := by
  have n : e≠0:=fun t=>by rw [t,zero_mul] at r;norm_num at r
  refine ⟨n,?_⟩
  field_simp
  linear_combination r

omit v [CharZero E] in
theorem base (r : e*(γ-1)=8) (m : T≠0) :
    coeff γ T 0=polar T 0*(-(e+8)/36) ∧
    fifth_term γ T 0=polar T 0*((e+8)/288) := by
  obtain ⟨g,rfl⟩:=mass_scale r
  simp only [coeff,TurnStart.slope,fifth_term,polar,height,sub_zero,add_sub_cancel_right]
  constructor <;> field_simp <;> ring

omit v [CharZero E] in
theorem altitude (r : e*(γ-1)=8) (m : S≠0) :
    coeff γ 0 S=polar 0 S*(-2-e/36) ∧
    fifth_term γ 0 S=polar 0 S*((e+44)/288) := by
  obtain ⟨g,rfl⟩:=mass_scale r
  simp only [coeff,TurnStart.slope,fifth_term,polar,height,zero_sub,mul_zero,add_sub_cancel_right]
  constructor <;> field_simp <;> ring

end
end Three.TurnFifth
