import LevelCriterionFinal

/-! Two null directions and their sum force a symmetric three-dimensional form to be singular. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


section
variable {K : Type} [CommRing K]

def disc (A B C U V W : K) := A*(B*C-W^2) - B*V^2 - C*U^2 + 2*U*V*W

def bend2 (d e A B U : K) := d^2*B - d*e*(U+U) + e^2*A

theorem singular [IsDomain K] {A B C U V W d e f : K} (a : (2:K) ≠ 0)
    (j : d ≠ 0) (k : bend2 d e A B U = 0) (l : bend2 d f A C V = 0)
    (t : bend2 d (e+f) A (B+C+2*W) (U+V) = 0) :
    disc A B C U V W = 0 := by
  unfold bend2 at k l t
  have b : d^2*B = 2*d*e*U-e^2*A := by linear_combination k
  have c : d^2*C = 2*d*f*V-f^2*A := by linear_combination l
  have w : d^2*W = d*e*V+d*f*U-e*f*A := by
    apply mul_left_cancel₀ a
    linear_combination t-k-l
  apply (mul_eq_zero.mp (show d^4 * disc A B C U V W = 0 from ?_)).resolve_left (pow_ne_zero 4 j)
  calc
    _ = A*((d^2*B)*(d^2*C)-(d^2*W)^2) -
        d^2*((d^2*B)*V^2+(d^2*C)*U^2-2*U*V*(d^2*W)) := by unfold disc; ring
    _ = 0 := by rw [b,c,w];ring

def delta (a b c x y z : K) :=
  disc (a*x) (c*y) (a*y+c*x-2*b*z) (-(b*z)) (a*z-b*x) (c*z-b*y)

theorem factor (a b c x y z : K) :
    delta a b c x y z = (a*c-b*b)*(x*y-z*z)*(a*y+2*b*z+c*x) := by
  unfold delta disc
  ring

end

end
end Three.TriangleForm
