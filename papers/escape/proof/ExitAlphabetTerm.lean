import ExitAlphabetMap

/-! Read a first-order expansion by a single formal directional derivative. -/
namespace Three.ExitAlphabet
noncomputable section
open MvPolynomial ExitRate ExitLift ExitSeries LineValue ExitPulse
variable {E K : Type} [Field E] [Field K] {s : E} {D W : E → E} {k : ℝ →+* E}
  {P : LineValue.Point K E} {r : Edge → E} {a b ε : Edge → ℝ}


variable {i : ℝ →+* K}

lemma first [CharZero K] (n : s≠0) (u : Value P s⁻¹ 0)
    (r₀ : ∀ j,r j^2=normSq s (P.i (i (a j))) (P.i (i (b j))))
    (w : ∀ j, Value P (r j/s) (i (ε j))) (d : ∀ j,ε j^2=1)
    (l : Slot) :
    Term P s (input (P.i.comp i) s r a l) (i (lead ε l)) (i (nextAt ε l)) := by
  rcases l with ⟨j,t⟩
  have z : i (ε j)^2=1 := by rw [←map_pow,d,map_one]
  fin_cases t
  · simpa [input,lead,nextAt] using inverse n u (w j) z
  · simpa [input,lead,nextAt] using slack n u (w j) z (r₀ j)
  · simpa [input,lead,nextAt] using cube n u (w j) z
  · simpa [input,lead,nextAt] using late n u (w j) z (r₀ j)

theorem coefficient [CharZero K] (n : s≠0) (u : Value P s⁻¹ 0)
    (r₀ : ∀ j,r j^2=normSq s (P.i (i (a j))) (P.i (i (b j))))
    (w : ∀ j, Value P (r j/s) (i (ε j))) (d : ∀ j,ε j^2=1)
    (p : Expr) :
    Term P s (run (P.i.comp i) s r a p) (i (start ε p)) (i (pulse ε p)) := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    rw [run_C,start_C,pulse_C,map_zero,RingHom.comp_apply]
    exact ExitSeries.const _ _ _
  | add p q x y =>
    rw [map_add,map_add,(rule ε).add,map_add,map_add]
    exact x.add y
  | mul_X p j x =>
    rw [map_mul,map_mul,(rule ε).mul,run_X,start_X,pulse_X,map_add,map_mul,map_mul,map_mul]
    exact x.mul (first n u r₀ w d j)

end
end Three.ExitAlphabet
