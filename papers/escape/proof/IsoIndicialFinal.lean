import IsoIndicialDifference

/-! An indicial estimate through one integer order, without choosing Puiseux expansions. -/
namespace Three.IsoIndicial
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {z L R W T : E} {l r : K} {H : E → E}
  {m : Row E} {q : Row K}


variable [CharZero K] [CharZero E] {n : ℕ}

theorem Values.raise (j : Values P m q) (u : Data P H z) (e : m.op H L=0)
    (b : Value P L l) (f : Value P T l)
    (start : Value P ((L-T)/z^n) 0)
    (v : m.op H T / z^(n+1) ∈ P.S)
    (no : ∀ ρ : ℚ, n<ρ → ρ<(n:ℚ)+1 → q.indicial l (ρ:K)≠0) :
    (L-T)/z^(n+1) ∈ P.S := by
  by_contra p
  have k : L-T≠0 := fun a=>p (by rw [a,zero_div];exact P.S.zero_mem)
  obtain ⟨r,t⟩:=u.value k
  obtain ⟨r₁,t₁,h₁⟩:=u.positive start (div_ne_zero k (pow_ne_zero _ u.nz))
  obtain ⟨r₂,t₂,h₂⟩:=u.pole p
  have a: r-n=r₁ := by exact_mod_cast (LineBinary.shifted u k t n).unique h₁
  have h: r-(n+1:ℕ)=r₂ := by exact_mod_cast (LineBinary.shifted u k t (n+1)).unique h₂
  push_cast at h
  have l₀:=no r (by linarith) (by linarith)
  have w := j.indicial_at u.quiet b f t
  have d : (L-T)/z^(n+1)*multiplier m H L T (ratio H (L-T)) = -(m.op H T/z^(n+1)) := by
    rw [div_mul_eq_mul_div,←difference m u.law k,e,zero_sub,neg_div]
  have y:=P.S.mul_mem (P.S.neg_mem v) (w.unit l₀)
  rw [←d,mul_inv_cancel_right₀ (w.ne l₀)] at y
  exact p y

theorem Values.first (j : Values P m q) (u : Data P H z) (e : m.op H L=0)
    (b : Value P L l) (v : m.op H (P.i l)/z ∈ P.S)
    (no : ∀ ρ : ℚ, 0<ρ → ρ<1 → q.indicial l (ρ:K)≠0) :
    (L-P.i l)/z ∈ P.S := by
  simpa using j.raise (n:=0) u e b (P.const l) (by simpa using b.sub (P.const l))
    (by simpa using v) (by simpa using no)
end
end Three.IsoIndicial
