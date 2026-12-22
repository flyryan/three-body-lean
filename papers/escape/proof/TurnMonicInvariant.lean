import TurnMonicWeight

/-! Stable monic polynomials have constant weighted coefficients. -/
namespace Three.TurnMonic
noncomputable section
open TurnField TurnProject LineField ZPlane LogPole LinePole Locus Polynomial
variable {K E : Type*} [Field K] [Field E] {ψ : K[X] →+* E}
  {D Z : E → E} {d : K → K} {p q : K[X]} {a : K} {x A : E}


theorem scaled_coeff (s : Law d) (n : a≠0) (m : p.Monic) (h : p ∣ flow s a p)
    (i : ℕ) (v : i ≤ p.natDegree) :
    d (p.coeff i * a^(p.natDegree-i))=0 := by
  have e:=congrArg (fun q : K[X]=> q.coeff i) (law s m h)
  simp only [read,coeff_C_mul] at e
  apply mul_left_cancel₀ n
  rw [prodD s,mul_zero]
  have b:=LogPole.powers s a (p.natDegree-i)
  rw [Nat.cast_sub v] at b
  linear_combination -a^(p.natDegree-i)*e + p.coeff i * b

structure Normal (ψ : K[X] →+* E) (D Z : E → E) (A : E) (p : K[X]) : Prop where
  split : Separated D Z A (ψ p)
  coeff : ∀ i : ℕ, i ≤ p.natDegree → ∃ n : ℕ, D (ψ (C (p.coeff i)) * A^n)=0

theorem lifted (w : Swap ψ D Z d) (a : K) (p : K[X]) :
    IsoResidue.along D Z (ψ (C a)) (ψ p)=ψ (flow w.coeff a p) := by
  simp only [IsoResidue.along,flow,w.varies,w.by_coefficient,w.by_degree,map_mul,map_sub]

theorem coefficient (w : Swap ψ D Z d) (n : a≠0) (m : p.Monic)
    (h : p ∣ flow w.coeff a p) (i : ℕ) (v : i ≤ p.natDegree) :
    D (ψ (C (p.coeff i)) * ψ (C a)^(p.natDegree-i))=0 := by
  rw [←map_pow,←map_mul,←map_pow,←map_mul,w.varies,scaled_coeff w.coeff n m h i v,map_zero,map_zero]

end
end Three.TurnMonic
