import DilationLengths

/-! A preserved prime family with a scale-invariant position ideal and one missing in-plane change has equal partners. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


theorem isosceles (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (e : conical S) (l : limited S) : m.isosceles S := by
  obtain ⟨U,k,b⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := b _ (Jacobi.pos_root w.valid i)
  obtain ⟨F,Z,j⟩ := actual w v n a t
  exact lift_symmetry w v (j.symmetric (restricted w l)
    (recover_scale w (differential e)) (read_newton w n t) (matrix_force m _))

theorem classify (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (a : ¬algebraicRates S)
    (e : conical S) :
    (limited S ↔ m.isosceles S) ∧ (Shape.lengths S ↔ m.isosceles S) :=
  ⟨⟨isosceles s p v n a e,fun z => distort n z.lengths⟩,
    ⟨fun t => isosceles s p v n a e (distort n t),fun z => z.lengths⟩⟩

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : m.Persists S) (n : ∃ r∈S, area r≠0) (e : conical S) (l : limited S)
    (z : ¬m.isosceles S) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S := by
  have t : algebraicRates S := by
    by_contra y
    exact z (isosceles s p v n y e l)
  exact ⟨(rates_iff p).mpr t,t,rates_finite s p t⟩

end
end Three.Dilation
