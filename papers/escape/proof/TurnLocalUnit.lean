import TurnLocalRecord

/-! The leading five terms on regular and vanishing branches. -/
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


theorem regular (g : Value P w a) (p : Value P pt 0) (k : Value P (L z w b) 16) :
    Record P Hz z w 0 (e/8) 0 0 a (e/16*a) := by
  refine ⟨⟨p,?_,?_⟩,ordinary v.data (TurnMild.size v g p k)⟩
  · simpa only [map_zero,sub_zero] using (TurnMild.quadratic v g p k).val
  simpa only [map_zero,sub_zero,zero_div,map_div₀,map_ofNat] using TurnMild.residual v g p k

lemma early_zero (p : Value P pt 5) : Value P (w/z^2) 0 := by
  have m:=(TurnLeading.powers v.data 2).rate
  have j:=TurnOrder.compare v.data.law v.state.nw (pow_ne_zero 2 v.data.nz) p m
  have l : Value P (ratio Hz (w/z^2)) ((3:ℚ):K) := by norm_num at j ⊢;exact j
  obtain ⟨s,u⟩:=v.data.full _ (v.data.no_pole l (by norm_num))
  rcases TurnOrder.fork v.data (div_ne_zero v.state.nw (pow_ne_zero _ v.data.nz)) l u with t|t
  · norm_num at t
  exact t.2 ▸ u

theorem vanishing (g : Value P w 0) (p : Value P pt 5) (k : Value P (L z w b) (8/3)) :
    Record P Hz z w 5 (TurnFive.byy e) 0 0 0 0 := by
  refine ⟨from_jet v.data ⟨?_⟩,ordinary v.data (by simpa using early_zero v p)⟩
  simpa only [map_ofNat] using (TurnCubic.third_order v g p k).2.val

end
end Three.TurnLocal
