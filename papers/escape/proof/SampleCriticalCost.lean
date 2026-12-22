import SampleCriticalPartial

/-! A common exponent for the coercive penalty and its stationary equations. -/
namespace Three.SampleCritical
noncomputable section
open MvPolynomial Filter Topology SampleSwap
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


def weight (d : ℕ) (x : ι → ℝ) : ℝ := ∑ i,x i^(2*d)

def cost (φ : R →+* ℝ) (f : MvPolynomial ι R) (d : ℕ) (L : ℝ) (x : ι → ℝ) : ℝ :=
  (↑(2*d) : ℝ) * L * (eval₂Hom φ x f)^2 + weight d x

lemma shift [DecidableEq ι] (x : ι → ℝ) (i : ι) (d : ℕ) :
    HasDerivAt (fun t => weight d (move x i t))
      ((↑(2*d) : ℝ) * x i ^ (2*d-1)) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun j t => (move x i t j)^(2*d))
    (A':=fun j => (↑(2*d):ℝ)*x j^(2*d-1)*(if j=i then (1:ℝ) else 0)) (x:=0)
    (fun j _ => by
      have k := (along_move x i j).pow (2*d)
      rw [move_zero] at k
      exact k)
  simpa [weight,mul_ite] using h

theorem station (φ : R →+* ℝ) (f : MvPolynomial ι R) {d : ℕ} (hd : 0<d)
    (L : ℝ) (x : ι → ℝ) (h : ∀ z, cost φ f d L x ≤ cost φ f d L z) (i : ι) :
    x i ^ (2*d-1) = -L * eval₂Hom φ x (pderiv i (f^2)) := by
  classical
  have e : IsLocalMin (fun t => cost φ f d L (move x i t)) (0:ℝ) := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [move_zero]
    exact h _
  have u := ((partial_move φ (f^2) x i).const_mul ((↑(2*d):ℝ)*L)).add (shift x i d)
  simp only [map_pow] at u
  have v := e.hasDerivAt_eq_zero u
  apply mul_left_cancel₀ (show (↑(2*d):ℝ)≠0 by positivity)
  linear_combination v

end
end Three.SampleCritical
