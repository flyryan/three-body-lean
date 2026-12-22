import PolePairRead

/-! Read one interaction at either pole by exchanging the two linear factors. -/
namespace Three.PolePair
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule 
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} 


def pair (a b p q r u v : ℝ) (s : ℝ) :=
  p * term a b 2 2 s + q * term a b 3 1 s + r * term a b 1 3 s +
    u * term a b 2 1 s + v * term a b 1 2 s

def coeff (a b p q r u v : ℝ) :=
  (-2*p+q+r)/(b-a)^3 + (v-u)/(b-a)^2

lemma first (l : b≠a) (p q r u v : ℝ) :
    Read a (pair a b p q r u v) (coeff a b p q r u v) := by
  have z : Read a (pair a b p q r u v)
      (p*(-2*((b-a)⁻¹)^3)+q*((b-a)⁻¹)^3+r*((b-a)⁻¹)^3+
      u*(-((b-a)⁻¹)^2)+v*((b-a)⁻¹)^2):=⟨plus (plus (plus (plus (times p (two_two l)) (times q (three_one l)))
    (times r (simple l 3))) (times u (two_one l))) (times v (simple l 2))⟩
  apply z.replace (Filter.Eventually.of_forall (fun _=>rfl))
  unfold coeff
  simp only [div_eq_mul_inv,inv_pow]
  ring

lemma second (l : b≠a) (p q r u v : ℝ) :
    Read b (pair a b p q r u v) (-coeff a b p q r u v) := by
  apply (first l.symm p r q v u).replace
  · filter_upwards with s
    unfold pair
    rw [switch b a 2 2,switch b a 3 1,switch b a 1 3,switch b a 2 1,switch b a 1 2]
    ring
  unfold coeff
  rw [show a-b= -(b-a) by ring]
  simp only [Odd.neg_pow (by decide : Odd 3),neg_sq,div_neg]
  ring

end
end Three.PolePair
