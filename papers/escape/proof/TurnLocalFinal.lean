import TurnLocalUnit

/-! Exhaustive coefficient data at zero, in a form that adds over conjugates. -/
namespace Three.TurnLocal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnZero TurnRoots TurnDiff TurnFlat

local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h)
include v


theorem pole (n : w∉P.S) :
    Record P Hz z w (-3) (TurnOdd.p2 γ T S) u₀
      (TurnStart.coeff γ T S) (TurnStart.slope T S) (TurnFifth.fifth_term γ T S) :=
  ⟨from_jet v.data (TurnOdd.rate v n),TurnFifth.fifth v n⟩

theorem classify :
    (∃ a : K, a≠0 ∧ Record P Hz z w 0 (e/8) 0 0 a (e/16*a)) ∨
    Record P Hz z w 5 (TurnFive.byy e) 0 0 0 0 ∨
    (w∉P.S ∧ Record P Hz z w (-3) (TurnOdd.p2 γ T S) u₀
       (TurnStart.coeff γ T S) (TurnStart.slope T S) (TurnFifth.fifth_term γ T S)) := by
  by_cases n : w∈P.S
  · rcases TurnRoots.regular v n with ⟨p,k,a,g,x⟩|⟨p,k,g⟩
    · exact .inl ⟨a,x,regular v g p k⟩
    exact .inr (.inl (vanishing v g p k))
  exact .inr (.inr ⟨n,pole v n⟩)

end
end Three.TurnLocal
