import LinePlacesOrigin

/-! Any chart generating the original shape has a sufficiently large base field. -/
namespace Three.LinePlaces
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s z : E} {D : E → E} {i : K →+* E} {j h : FieldOf K →+* E}


omit [CharZero K] [CharZero E] in
theorem contained (m : Param i s j) {T : Subfield E} (x : s∈T) (f : ∀ b, i b∈T) :
    j.fieldRange ≤ T := by
  have p (a : K[X]) : j (LineChart.put K a)∈T := by
    induction a using Polynomial.induction_on' with
    | add a b u v => rw [map_add,map_add]; exact T.add_mem u v
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
      exact T.mul_mem (show j (scalar K a)∈T by rw [m.base];exact f a)
        (T.pow_mem (show j (coordinate K)∈T by rwa [m.var]) _)
  rintro _ ⟨y,rfl⟩
  obtain ⟨a,b,n,e⟩ := (LineChart.parameter K).cover y
  rw [(eq_div_iff n).mpr e,map_div₀]
  exact T.div_mem (p a) (p b)

omit [CharZero K] [CharZero E] in
theorem same (m : Param i s j) (r : Param i z h)
    (x : s∈h.fieldRange) (y : z∈j.fieldRange) :
    j.fieldRange=h.fieldRange :=
  le_antisymm (contained m x (fun b => ⟨_,r.base b⟩))
    (contained r y (fun b => ⟨_,m.base b⟩))

end
end Three.LinePlaces
