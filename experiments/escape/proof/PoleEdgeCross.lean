import PolePairFinal

/-! Pair the two ordered transverse interactions before reading their residues. -/
namespace Three.PoleEdge
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} {C D : ℝ}

def cross (a b x y C D p q : ℝ) : ℝ → ℝ :=
  pair a b ((C*q+D*p)/(4*(x*y)^3)) (-(C*p*y/x)/(x*y)^3)
    (-(D*q*x/y)/(x*y)^3) 0 0

def line (a b x y C D : ℝ) : ℝ → ℝ :=
  pair a b 0 0 0 (C*y/(x*y)^3) (D*x/(x*y)^3)

def twist (x y C D p q : ℝ) :=
  C*(q/2+p*y/x) + D*(p/2+q*x/y)

def shift3 (a b x y : ℝ) := x*y*(b-a)

lemma cross_coeff (a b x y C D p q : ℝ) :
    coeff a b ((C*q+D*p)/(4*(x*y)^3)) (-(C*p*y/x)/(x*y)^3)
      (-(D*q*x/y)/(x*y)^3) 0 0 = -twist x y C D p q / (shift3 a b x y)^3 := by
  unfold coeff twist shift3
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  ring

lemma line_coeff (a b x y C D : ℝ) :
    coeff a b 0 0 0 (C*y/(x*y)^3) (D*x/(x*y)^3) =
      (D*x-C*y) / ((x*y)*(shift3 a b x y)^2) := by
  unfold coeff shift3
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  ring

end
end Three.PoleEdge
