import LineTameClear

/-! The residue of the logarithmic derivative measures the normalized order. -/
namespace Three.LineTame
noncomputable section
open ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {z x y : E} {H D : E → E} {q : ℚ}


omit [CharZero K] [CharZero E] in
theorem unit_value (s : Quiet P H) (h : x∈P.S) (k : x⁻¹∈P.S) :
    Value P (ratio H x) 0 := by
  rw [ratio,div_eq_mul_inv]
  exact small_product (s.small _ h) k

omit [CharZero E] in
theorem uniform_value {m : ℕ} (s : Quiet P H) (n : m ≠ 0)
    (h : x∈P.S) (k : x⁻¹∈P.S) (j : x≠0)
    (g : H (P.u^m*x)=P.u^m*x) :
    Value P (ratio H P.u) (1/(m:K)) := by
  have u := mul_ne_zero (pow_ne_zero m P.loc.ne) j
  have w : Value P (ratio H (P.u^m*x)) 1 := by
    rw [ratio,g,div_self u]
    exact P.one
  rw [product s.law (pow_ne_zero m P.loc.ne) j,power s.law P.loc.ne] at w
  have v := w.sub (unit_value s h k)
  rw [add_sub_cancel_right,sub_zero] at v
  exact (P.nat m).reduce (Nat.cast_ne_zero.mpr n) v rfl

theorem Data.parameter (u : Data P H z) : ∃ q : ℚ, 0<q ∧ Value P (ratio H P.u) (q:K) := by
  obtain ⟨m,n,x,l,t,j,a⟩ := small_factor u.vanish u.nz
  have h := u.hz
  rw [a] at h
  refine ⟨1/(m:ℚ),by positivity,?_⟩
  push_cast
  exact uniform_value u.quiet n l t j h

theorem Data.finite (u : Data P H z) (h : x∈P.S) (j : x≠0) :
    ∃ q : ℚ, 0≤q ∧ Value P (ratio H x) (q:K) ∧ (q=0 → x⁻¹∈P.S) := by
  obtain ⟨m,y,t,b,rfl⟩ := P.loc.unit_part h j
  have ny : y≠0 := fun e => j (by rw [e,mul_zero])
  obtain ⟨q,d,g⟩ := u.parameter
  refine ⟨(m:ℚ)*q,by positivity,?_,?_⟩
  · rw [product u.law (pow_ne_zero _ P.loc.ne) ny,power u.law P.loc.ne]
    push_cast
    simpa only [add_zero] using ((P.nat m).mul g).add (unit_value u.quiet t b)
  intro l
  have a : (m:ℚ)=0 := (mul_eq_zero.mp l).resolve_right d.ne'
  have i : m=0 := by exact_mod_cast a
  rwa [i,pow_zero,one_mul]

end
end Three.LineTame
