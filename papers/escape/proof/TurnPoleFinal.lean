import TurnPoleTangent

/-! A ramification-independent zero for the scaling logarithm of the final coefficient. -/
namespace Three.TurnPole
noncomputable section
open LogPole LinePole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y H : E}
  {D Y Z : E → E} {N i k : ℕ} {c : ℕ → E}


open LineValue

theorem conclusion (a : Crossing S u D Y) (v : Pole S u H k) (p : Recurrence D Y H N c)
    (d : Law Z) (t : Stable S Z) (r : Z u=0) (s : Z (Y u)=0) :
    Multiple S u (ratio Z (c N)) := by
  rw [ratio,div_eq_mul_inv]
  exact (derivative a v p d t r s N le_rfl).times (units a v p N le_rfl).2

theorem point {K : Type*} [Field K] {P : Point K E}
    (a : Crossing P.S P.u D Y) (v : Pole P.S P.u H k) (p : Recurrence D Y H N c)
    (d : Law Z) (t : Stable P.S Z) (r : Z P.u=0) (s : Z (Y P.u)=0) :
    Value P (ratio Z (c N)) 0 :=
  Value.small.mpr (conclusion a v p d t r s)

end
end Three.TurnPole
