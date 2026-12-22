import TurnHighFinal

/-! A two-component test at every possible order through the first. -/
namespace Three.TurnFourth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnHigh TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
local notation "mc" => mass z (P.i γ) (ratio H w)
include v


omit v in
theorem through (u : Data P H z) (a : Value P x 0) (b : Value P y 0)
    (test : ∀ (W : E) (q : ℚ) (i j : K), 0<q → q≤1 → Scale P H W q →
      Value P (z^2/W) 0 → Read P H W x q i → Read P H W y q j → i=0 ∧ j=0) :
    Value P (x/z) 0 ∧ Value P (y/z) 0 := by
  have c : x/z^1 ∈ P.S ∧ y/z^1 ∈ P.S := by
    by_contra f
    have d : ∃ (W : E) (i j : K), W/z^1∉P.S ∧ Value P W 0 ∧
         Value P (x/W) i ∧ Value P (y/W) j ∧ (i≠0 ∨ j≠0) := by
      by_cases m : x/z^1∈P.S
      · obtain ⟨w,j,i,t,o,h,k,r⟩:=dominant u b a (fun p=>f ⟨m,p⟩)
        exact ⟨w,i,j,t,o,k,h,r.symm⟩
      exact dominant u a b m
    obtain ⟨w,i,j,t,o,h,k,r⟩:=d
    obtain ⟨q,lo,hi,g,d⟩:=early u o t
    have e : Value P (z^2/w) 0 := by
      simpa [←mul_div_assoc,sq] using u.vanish.mul d
    obtain ⟨rfl,rfl⟩:=test w q i j lo (by simpa using hi.le) g e (g.read u h) (g.read u k)
    exact r.elim (· rfl) (· rfl)
  simp only [pow_one] at c
  obtain ⟨i,p⟩:=u.full _ c.1
  obtain ⟨j,r⟩:=u.full _ c.2
  have f : Scale P H z ((1:ℚ):K):=⟨u.nz,by simpa using uniform u⟩
  obtain ⟨rfl,rfl⟩:=test z 1 i j (by norm_num) le_rfl f
    (by rw [sq,mul_div_cancel_right₀ _ u.nz];exact u.vanish) (f.read u p) (f.read u r)
  exact ⟨p,r⟩

end
end Three.TurnFourth
