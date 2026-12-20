import LineRingFinal

/-! Excluding poles of the rescaled quantity, even on ramified branches. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}


omit [CharZero K] [CharZero E] in
theorem two (P : LineValue.Point K E) : Value P 2 2 := by
  simpa only [one_add_one_eq_two] using P.one.add P.one

theorem regular (u : Data P H z) (b : Scale H (-1) A L r C f)
    (t : Value P r q) (j : Value P C (-d)) (k : Value P f 0) : L∈P.S := by
  by_contra w
  have e : q*(q+1)=0 := by
    by_contra m
    exact w (b.value u.quiet t m j k).reg
  have n : L≠0 := fun a => w (by rw [a];exact P.S.zero_mem)
  obtain ⟨ρ,p,h⟩ := u.pole w
  have i := inverse_at_pole w
  have g : ratio H L = 1-r + 2*C*L⁻¹ := by
    have v := b.second
    rw [b.factor] at v
    rw [ratio,div_eq_iff n]
    linear_combination v - 2*C*inv_mul_cancel₀ n
  rw [g] at h
  have s := h.unique ((P.one.sub t).add (((two P).mul j).mul i))
  have a : (ρ:K)=1 ∨ (ρ:K)=2 := by
    rcases mul_eq_zero.mp e with g|g
    · left;linear_combination s - g
    right;linear_combination s - g
  have a' : ρ=1 ∨ ρ=2 := by exact_mod_cast a
  rcases a' with rfl|rfl <;> norm_num at p

end
end Three.LineBinary
