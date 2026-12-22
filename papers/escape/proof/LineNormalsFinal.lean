import LineNormalsExtend

/-! The three physical weights exclude every positive-degree velocity recurrence -/
namespace Three.LineNormals
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare ComplexConjugate
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {N : ℕ} {c : ℕ → E} {A B F : Ray ℂ} {S : Subring K} {x y : ℂ} {r s t : ℝ}


def kinetic (φ : K[X] →+* E) (ι : ℂ →+* K) (z b : K) (x y : ℂ) (r s t : ℝ) :=
  LineTriple.force φ z b (lift ι (ray x r)) (lift ι (ray y s)) (lift ι (ray (x+y) t))

theorem obstruction (w : LineField.Chart φ D Z δ) (o : LineAgreement.Origin δ z S)
    (ι : ℂ →+* K) (l : ∀ u, δ (ι u) = 0) (d : δ b = 0)
    (i : independent x y) (a : 0 < r) (f : 0 < s) (j : 0 < t) (m : 0 < N) :
    ¬ Recurrence D Z (kinetic φ ι z b x y r s t) N c := by
  intro q
  have g := good ι l o.dz d i a f j
  have ne := (map_ne_zero_iff ι ι.injective).mpr (positive i a j s)
  rw [map_add,map_add] at ne
  have v := LineAgreement.necessary w g o q m ne
  rw [←total_lift] at v
  have n := nonzero (proper i.left a) (proper i.flip.left f) (proper i.last.left j)
    (slope i) (slope i.last).symm (slope i.next)
  exact (map_ne_zero_iff ι ι.injective).mpr n v

end
end Three.LineNormals
