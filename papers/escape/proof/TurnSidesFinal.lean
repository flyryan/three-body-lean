import TurnSidesSpin

/-! Axial poles have exactly order minus one half and can only occur with a rotating base. -/
namespace Three.TurnSides
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Here P D z R w b e γ T S h r)
include v


theorem half (j : N r=0) (p : w∉P.S) :
    S=0 ∧ Value P (ratio (logD D z) w) ((-1/2:ℚ):K) := by
  rcases v.axis with ⟨u,s⟩|⟨t,s⟩
  · obtain ⟨q,n,g⟩:=v.data.pole p
    obtain ⟨m,f⟩:=v.data.value v.state.nb
    have nr:=mul_ne_zero (by norm_num : (2:K)≠0) v.nr
    have l : Value P (ratio (logD D z) z) ((1:ℚ):K):=by simpa using uniform v.data
    obtain ⟨y,k,_⟩:=leading v.data v.data.nz v.state.nb l f (base_source v p s)
      (mul_ne_zero nr (neg_ne_zero.mpr u))
    have a:=direction v j g f (y.mul (gravity_force v p))
    have e : (m:K)/(2*r*(-T)) * -(T*r^3)=m/2 := by
      rw [pow_succ,show r^2=1 from sub_eq_zero.mp j]
      field_simp [v.nr,u]
    rw [e] at a
    have r₀ : q= -1/2:=by
      apply TurnOrder.side n k
      apply Rat.cast_injective (α:=K)
      push_cast
      exact a
    exact ⟨s,r₀ ▸ g⟩
  exact (height v j p t s).elim

theorem vanishes (j : N r=0) : Value P (z*w) 0 := by
  by_cases t : w∈P.S
  · obtain ⟨k,r⟩:=v.data.full _ t
    simpa using v.data.vanish.mul r
  have g:=(uniform v.data).add (half v j t).2
  rw [←LinePole.product v.data.law v.data.nz v.state.nw] at g
  have a : Value P (ratio (logD D z) (z*w)) ((1/2:ℚ):K):=by
    convert g using 1
    push_cast
    ring
  obtain ⟨c,h⟩:=v.data.full _ (v.data.no_pole a (by norm_num))
  rcases fork v.data (mul_ne_zero v.data.nz v.state.nw) a h with l|l
  · norm_num at l
  exact l.2 ▸ h

end
end Three.TurnSides
