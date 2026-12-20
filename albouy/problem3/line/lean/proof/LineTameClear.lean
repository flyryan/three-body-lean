import LineTameLocal

/-! Strip a denominator by differentiating the base parameter and then passing to residues. -/
namespace Three.LineTame
noncomputable section
open ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {z x y : E} {H D : E → E} {q : ℚ}


omit [CharZero K] in
theorem uniform (d : Law D) (s : Stable P.S D) (e : Value P z 0) (h : z≠0)
    (k : ratio D z ∈ P.S) : ratio D P.u ∈ P.S := by
  obtain ⟨m,n,x,l,t,j,rfl⟩ := small_factor e h
  rw [product d (pow_ne_zero _ P.loc.ne) j,power d P.loc.ne] at k
  have b := P.S.mul_mem (P.loc.inverse_int m n) (P.S.sub_mem k (log_unit s l t))
  rwa [add_sub_cancel_right,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr n)] at b

omit [CharZero K] in
theorem reduce (w : Full P) (d : Law D) (s : Stable P.S D)
    (f : ∀ k, D (P.i k)=0) (e : Value P z 0) (h : z≠0)
    (k : ratio D z ∈ P.S) : Quiet P D := by
  have b := uniform d s e h k
  refine ⟨d,?_⟩
  intro r c
  obtain ⟨a,t⟩ := w r c
  obtain ⟨y,l,g⟩ := t
  rw [sub_eq_iff_eq_add.mp g,d.add,prodD d,f,add_zero]
  apply Value.small.mpr
  refine ⟨_,P.S.add_mem (P.S.mul_mem b l) (s y l),?_⟩
  rw [mul_add,←mul_assoc,ratio,mul_div_cancel₀ _ P.loc.ne]

omit [CharZero K] in
theorem Data.stable (u : Data P H z) : Stable P.S H := by
  obtain ⟨m,k⟩ := u.bounded
  induction m with
  | zero => simpa [Stable] using k
  | succ m ih =>
    have g : ratio (logD H (P.u^(m+1))) z ∈ P.S := by
      rw [ratio,logD,u.hz,mul_div_cancel_right₀ _ u.nz]
      exact P.S.pow_mem P.loc.reg _
    have v := reduce u.full (logD_law u.law _) k
      (fun k => by rw [logD,u.fixed,mul_zero]) u.vanish u.nz g
    apply ih
    intro r h
    obtain ⟨y,t,a⟩ := Value.small.mp (v.small _ h)
    rw [logD,pow_succ',mul_assoc] at a
    rwa [mul_left_cancel₀ P.loc.ne a]

omit [CharZero K] in
theorem Data.quiet (u : Data P H z) : Quiet P H :=
  reduce u.full u.law u.stable u.fixed u.vanish u.nz (by
    rw [ratio,u.hz,div_self u.nz];exact P.S.one_mem)

end
end Three.LineTame
