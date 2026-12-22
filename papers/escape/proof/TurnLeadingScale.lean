import TurnRootsFinal

/-! Comparing a variable of possibly fractional order with a fixed integer power. -/
namespace Three.TurnLeading
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W : E} {n : ℕ} {l i j : K}


structure Scale (P : LineValue.Point K E) (H : E → E) (W : E) (l : K) : Prop where
  nz : W≠0
  rate : Value P (ratio H W) l

structure Read (P : LineValue.Point K E) (H : E → E) (W x : E) (l i : K) : Prop where
  val : Value P (x/W) i
  dot : Value P (H x/W) (l*i)

omit [CharZero K] in
lemma Scale.read (v : Scale P H W l) (u : Data P H z) (p : Value P (x/W) i) :
    Read P H W x l i := by
  have r:=(u.quiet.small _ p.reg).add (v.rate.mul p)
  rw [zero_add] at r
  refine ⟨p,?_⟩
  convert r using 1
  rw [IsoRatio.quotient u.law v.nz,ratio]
  field_simp [v.nz]
  ring

omit [CharZero K] [CharZero E] in
lemma powers (u : Data P H z) (n : ℕ) : Scale P H (z^n) (n:K) := by
  refine ⟨pow_ne_zero n u.nz,?_⟩
  rw [LinePole.power u.law u.nz]
  simpa only [mul_one] using (P.nat n).mul (uniform u)

theorem early (u : Data P H z) (s : Value P W 0) (a : W/z^n∉P.S) :
    ∃ q : ℚ, 0<q ∧ q<n ∧ Scale P H W (q:K) ∧ Value P (z^n/W) 0 := by
  have b : W≠0 := by
    intro e
    rw [e,zero_div] at a
    exact a P.S.zero_mem
  obtain ⟨q,g,h⟩:=u.positive s b
  have j:=compare u.law b (pow_ne_zero n u.nz) h (powers u n).rate
  have k : Value P (ratio H (W/z^n)) (((q-n):ℚ):K) := by push_cast;exact j
  exact ⟨q,g,sub_neg.mp (negative u k a),⟨b,h⟩,by simpa only [inv_div] using inverse_at_pole a⟩

end
end Three.TurnLeading
