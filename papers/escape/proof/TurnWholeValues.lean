import TurnWholeRatio

/-! Two local readings of the quadratic numerator, without dividing by the leading coefficient. -/
namespace Three.TurnWhole
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q : Point K E}
  {S : Subring E} {h g b x y q w r : E} {u : K}


def reading (h g b r : E) := (2*(h*r^2)+g*r)/(h*r^2+g*r+b)

theorem low (i : h∈P.S) (k : g∈P.S) (n : b≠0) (j : b⁻¹∈P.S) (m : Value P r 0) :
    Value P (reading h g b r) 0 := by
  have z : Value P (r^2) 0:=by simpa using m.pow 2
  have x:=vanish z i
  have y:=vanish m k
  have w:=vanish x (show (2:E)∈P.S by simp)
  exact small n j (by simpa using w.add y) (by simpa using x.add y)

theorem high (i : h∈P.S) (k : g∉P.S) (j : b∈P.S) (u : r≠0) (v : r∈P.S) (s : r⁻¹∈P.S) :
    Value P (reading h g b r) 1 := by
  have a : g*r∉P.S:=by
    intro e
    apply k
    simpa only [mul_inv_cancel_right₀ u] using P.S.mul_mem e s
  have z:=P.S.mul_mem i (P.S.pow_mem v 2)
  rw [reading,add_right_comm (h*r^2) (g*r) b]
  exact dominant a (P.S.mul_mem (show (2:E)∈P.S by simp) z)
    (P.S.add_mem z j)

end
end Three.TurnWhole
