import PlanarRatesFinal

/-! Removing a single transverse pole from a logarithmic coefficient. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


structure Local (S : Subring E) (u : E) : Prop where
  reg : u ∈ S
  ne : u ≠ 0
  proper : u⁻¹ ∉ S
  decide : ∀ {x}, x ∈ S → x⁻¹ ∈ S ∨ Multiple S u x
  clear : ∀ x, LogPole.Clears S u x
  ints : ∀ n : ℕ, ((n:E)+1)⁻¹ ∈ S

variable (a : Local S u)
include a

lemma Local.impossible (h : Multiple S u x) (v : x⁻¹ ∈ S) (n : x ≠ 0) : False := by
  obtain ⟨y,t,e⟩ := h
  have k : u⁻¹ = y*x⁻¹ := by
    apply mul_left_cancel₀ a.ne
    rw [mul_inv_cancel₀ a.ne,←mul_assoc,←e,mul_inv_cancel₀ n]
  exact a.proper (k.symm ▸ S.mul_mem t v)

lemma Local.unit_part (v : x ∈ S) (n : x ≠ 0) :
    ∃ k : ℕ, ∃ y ∈ S, y⁻¹ ∈ S ∧ x = u^k*y := by
  obtain ⟨m,e⟩ := a.clear x⁻¹
  induction m generalizing x with
  | zero =>
    rw [pow_zero,one_mul] at e
    exact ⟨0,x,v,e,by simp⟩
  | succ m ih =>
    rcases a.decide v with b|⟨y,j,r⟩
    · exact ⟨0,x,v,b,by simp⟩
    have k : y ≠ 0 := fun g => n (by rw [r,g,mul_zero])
    rw [r,pow_succ,mul_inv,←mul_assoc,mul_inv_cancel_right₀ a.ne] at e
    obtain ⟨i,z,h,g,q⟩ := ih j k e
    exact ⟨i+1,z,h,g,by rw [r,q,pow_succ];ring⟩

lemma Local.inverse_int (n : ℕ) (e : n ≠ 0) : (n:E)⁻¹ ∈ S := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e
  rw [Nat.cast_succ];exact a.ints m

end
end Three.LinePole
