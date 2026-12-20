import AspectFinal

/-! A logarithmic derivative for a derivation which preserves a principal ideal. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {R : Type*} [CommRing R] {D : R → R} {u f b c : R}


def saturation (f u : R) : ℕ →o Ideal R where
  toFun n := {
    carrier := {x | f∣u^n*x}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change f∣u^n*(x+y)
      rw [mul_add]
      exact dvd_add hx hy
    smul_mem' := by
      intro c x h
      change f∣u^n*(c*x)
      rw [mul_left_comm]
      exact dvd_mul_of_dvd_right h c }
  monotone' := by
    intro a b h x p
    exact dvd_trans p (mul_dvd_mul (pow_dvd_pow u h) (dvd_refl x))

theorem contraction [IsDomain R] [IsNoetherianRing R]
    (n : f≠0) (k : ∀ i : ℕ, u^i∣b^(2*i)*f) : ∃ i : ℕ, u∣b^i := by
  obtain ⟨m,e⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) (saturation f u)
  obtain ⟨x,h⟩ := k (m+1)
  have l : x∈saturation f u (m+1) := by
    change f∣u^(m+1)*x
    rw [←h]
    exact dvd_mul_left _ _
  rw [←e (m+1) (Nat.le_succ m)] at l
  obtain ⟨z,t⟩ := (show f∣u^m*x from l)
  refine ⟨2*(m+1),z,?_⟩
  apply mul_right_cancel₀ n
  rw [h,pow_succ',mul_assoc,t]
  ring

end
end Three.LogPole
