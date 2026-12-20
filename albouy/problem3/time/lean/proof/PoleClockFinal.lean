import PoleClockResidue

/-! No elementary rational clock can advance at unit speed on this chart. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Field
variable {A : Field E} {x : E} {H J : ℝ × E → ℝ} {n : ℕ}


theorem Scaled.absurd (k : x ∈ A.O) (q : Fraction A.O x H)
    (e : A.Scaled n H x) : False := by
  induction n generalizing H with
  | zero => exact e.zero k q
  | succ n ih =>
    cases n with
    | zero =>
      obtain ⟨J,j,p⟩ := q.tail k
      exact Residue.impossible (A:=A) (H:=J) (e.leftover k q p j) k j
    | succ n =>
      obtain ⟨J,j,p⟩ := e.smaller k q
      exact ih j p

theorem multiplied {z : ℝ × E} {T : ℝ × E → ℝ} (a : DifferentiableAt ℝ T z)
    (b : A.act T z = 1) (u : H =ᶠ[𝓝 z] fun w => w.1^n * T w) :
    A.act H z + (n:ℝ)*z.1*A.a z*H z = z.1^n := by
  unfold act slope at b ⊢
  rw [u.fderiv_eq,u.self_of_nhds,fderiv_fun_mul (differentiableAt_fst.fun_pow n) a,
    fderiv_fun_pow n differentiableAt_fst, fderiv_fst]
  simp only [add_apply,smul_apply,smul_eq_mul,b,nsmul_eq_mul]
  change _ + T z * (_ * (-(z.1^2)*A.a z)) + _ = _
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]; ring

/-- If F and G are regularized readings of numerator and denominator,
the clock identity is required only where it makes sense, on the physical side. -/
def Runs (A : Field E) (F G T : ℝ × E → ℝ) :=
  ∀ x ∈ A.O, ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 → G z ≠ 0 →
    F z = G z * T z ∧ DifferentiableAt ℝ T z ∧ A.act T z = 1

theorem impossible {F G T : ℝ × E → ℝ}
    (p : Ready A.O F) (q : Ready A.O G) (v : Visible A.O G) (h : A.Runs F G T) : False := by
  obtain ⟨n,g,d,r,x,k,w⟩ := q.factor A.op v
  have a : Fraction A.O x (fun z => F z / g z) := ⟨_,_,p,d,w,rfl⟩
  have e : ∀ᶠ z in 𝓝 ((0:ℝ),x), 0 < z.1 →
      F z / g z = z.1^n * T z ∧ DifferentiableAt ℝ T z ∧ A.act T z = 1 := by
    filter_upwards [h _ k,r _ k,(d.analytic k).continuousAt.eventually_ne w] with z b c l
    intro u
    have y : G z ≠ 0 := by rw [c];exact mul_ne_zero (pow_ne_zero _ u.ne') l
    obtain ⟨j,f⟩ := b u y
    refine ⟨(div_eq_iff l).mpr ?_,f⟩
    rw [j,c]
    ring
  apply Scaled.absurd (n:=n) k a
  filter_upwards [eventually_eventually_nhds.mpr e] with z l
  intro b
  obtain ⟨_,b₁,b₂⟩ := l.self_of_nhds b
  apply multiplied b₁ b₂
  filter_upwards [l,continuousAt_fst.eventually (lt_mem_nhds b)] with y g i using (g i).1

end Field

end
end Three.PoleClock
