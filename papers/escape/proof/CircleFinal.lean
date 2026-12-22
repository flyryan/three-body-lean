import CircleRead

/-! Any side length equation forces an equal pair when the spin crosses the plane and there is velocity freedom. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem angled (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r ⋆₃ ℓ≠0) (a : ¬algebraicRates S)
    (l : Shape.lengths S) : m.isosceles S := by
  have b : ∃ r∈S, area r≠0 := by
    obtain ⟨r,k,u⟩ := n
    exact ⟨r,k,fun e => u (by rw [e,zero_dot])⟩
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,j⟩ := actual w v b a t
  have z := restricted w (distort b l)
  have i := scaling j z (restricted_rates w l) (tilt w n)
  exact lift_symmetry w v (j.symmetric z i (read_newton w b t) (matrix_force m _))

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r ⋆₃ ℓ≠0) (l : Shape.lengths S)
    (z : ¬m.isosceles S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    exact z (angled s p v n y l)
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.Circle
