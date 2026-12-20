import LineBinaryError

/-! An indicial bound without Puiseux expansions. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}
  {T W R : E} {l v : K} {m : ℕ} {ρ : ℚ}


omit [CharZero K] [CharZero E] in
theorem shifted (u : Data P H z) (g : W≠0)
    (h : Value P (ratio H W) q) (m : ℕ) :
    Value P (ratio H (W/z^m)) (q-m) := by
  have e : ratio H (W/z^m) = ratio H W - m := by
    rw [ratio,LineTame.split u.nz u.law u.hz,ratio]
    have n := u.nz
    field_simp
  rw [e]
  exact h.sub (P.nat m)

theorem multiplier (u : Data P H z) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L l) (f : Value P T l) (e : op H C Q L=0) (m : ℕ)
    (j : L-T ≠ 0) :
    ∃ ρ : ℚ, 0<ρ ∧ Value P (ratio H ((L-T)/z^m)) ((ρ:K)-m) ∧
      ∃ I : E, Value P I (chi d l (ρ:K)) ∧ (L-T)/z^m*I= -(op H C Q T/z^m) := by
  obtain ⟨ρ,k,h⟩ := u.positive (show Value P (L-T) 0 by simpa using b.sub f) j
  refine ⟨ρ,k,shifted u j h m,_,weight_at u.quiet c g b f h,?_⟩
  rw [div_mul_eq_mul_div,←difference u.law j,e,zero_sub,neg_div]

theorem bound (u : Data P H z) (c : Value P C (-d)) (g : Value P Q (4*d))
    (b : Value P L l) (f : Value P T l) (e : op H C Q L=0)
    (a : op H C Q T/z^m∈P.S)
    (no : ∀ ρ : ℚ, 0<ρ → chi d l (ρ:K)=0 → (m:ℚ) ≤ ρ) :
    (L-T)/z^m∈P.S := by
  by_contra t
  have w : L-T ≠ 0 := fun j => t (by rw [j,zero_div];exact P.S.zero_mem)
  obtain ⟨ρ,k,h,I,i,r⟩ := multiplier u c g b f e m w
  have l₀ : chi d l (ρ:K)=0 := by
    by_contra n
    have p := P.S.mul_mem (P.S.neg_mem a) (i.unit n)
    rw [←r,mul_inv_cancel_right₀ (i.ne n)] at p
    exact t p
  have h' : Value P (ratio H ((L-T)/z^m)) ((ρ-m:ℚ):K) := by push_cast;exact h
  exact t (u.no_pole h' (sub_nonneg.mpr (no ρ k l₀)))

end
end Three.LineBinary
