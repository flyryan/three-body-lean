import TurnRootsValues

/-! The three possible orders at the algebraic place R = 0. -/
namespace Three.TurnRoots
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero
variable (v : Near P D z w b e γ T S h)
include v


theorem regular (n : w∈P.S) :
    (Value P (ratio (logD D z) w) 0 ∧ Value P (L z w b) 16 ∧
     ∃ a, Value P w a ∧ a ≠ 0) ∨
    (Value P (ratio (logD D z) w) 5 ∧ Value P (L z w b) (8/3) ∧ Value P w 0) := by
  obtain ⟨q,l,p,_⟩:=v.data.finite n v.state.nw
  obtain ⟨c,k⟩:=v.data.full _ (bound v n l p)
  obtain ⟨j,f⟩:=read v n p k
  rcases solve j f with ⟨g,rfl⟩|⟨g,rfl⟩
  · exact .inl ⟨g ▸ p,k,invertible v.data p v.state.nw (by exact_mod_cast g)⟩
  obtain ⟨a,u⟩:=v.data.full w n
  rcases fork v.data v.state.nw p u with t|t
  · norm_num [t.1] at g
  exact .inr ⟨g ▸ p,k,t.2 ▸ u⟩

theorem orders :
    (Value P (ratio (logD D z) w) 0 ∧ Value P (L z w b) 16 ∧
     ∃ a, Value P w a ∧ a ≠ 0) ∨
    (Value P (ratio (logD D z) w) 5 ∧ Value P (L z w b) (8/3) ∧ Value P w 0) ∨
    (Value P (ratio (logD D z) w) (-3) ∧ Value P (U z w) (polar T S) ∧
     Value P (B z b) (height γ T S)) := by
  by_cases n : w∈P.S
  · exact (regular v n).imp_right .inl
  exact .inr (.inr ⟨pole_order v n,pole_unit v n,pole_height v n⟩)

end
end Three.TurnRoots
