import PoleTriangleFinal

/-! Diagonal interactions have no simple Laurent term. -/
namespace Three.PoleEquations
noncomputable section
open Filter Topology RealPole PoleTerm PoleRule PolePair PoleEdge PoleTriangle
variable {a b c d h ℓ s t u v w x y p q r A B : ℝ} {f g : ℝ → ℝ} {k l j : ℝ}

def selfPart (a b c u v w : ℝ) (n : ℕ) (s : ℝ) :=
  u*mono a n s + v*mono b n s + w*mono c n s

lemma no_self (a b c u v w h : ℝ) {n : ℕ} (e : n=3 ∨ n=4) :
    Read h (selfPart a b c u v w n) 0 := by
  have t:=(((PolePair.pure h a u e).sum (PolePair.pure h b v e)).sum (PolePair.pure h c w e))
  simp only [zero_add] at t
  exact t

lemma read_zero {n : ℕ} (p : OpenTest.primitive f) (hk : k≠0)
    (z : Read h g l) (e : Read h (fun t=>selfPart a b c u v w n t) 0)
    (eq : ∀ᶠ t in atTop, f t = k*(g t+selfPart a b c u v w n t)) :
    l=0 := by
  have j : k*(l+0)=0:=(((z.sum e).scale k).replace (eq.mono (fun _ i=>i.symm)) rfl).cancel p
  rw [add_zero] at j
  exact (mul_eq_zero.mp j).resolve_left hk

end
end Three.PoleEquations
