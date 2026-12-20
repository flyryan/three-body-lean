import FastZoneSum

/-! Collect the explicit powers of time without changing the observation variables. -/
namespace Three.FastZone
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {k n : ℕ} {c : Fin k → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {x : ℝ → Block k} {a : ℕ → Code k}

def inTime (k : ℕ) : Code k →+* Polynomial (Code k) :=
  eval₂Hom (Polynomial.C.comp C)
    (fun i : Sampled.Var k => i.elim Polynomial.X (fun j => Polynomial.C (X (some j))))

theorem reads (r : Block k) (t : ℝ) :
    Sampled.point t r = (Polynomial.eval₂RingHom (value r) t).comp (inTime k) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [Sampled.point,eval_C,RingHom.comp_apply,inTime,eval₂Hom_C,RingHom.comp_apply]
    change x = Polynomial.eval₂ (value r) t (Polynomial.C (C x))
    rw [Polynomial.eval₂_C,literal]
  intro i
  rw [Sampled.point,eval_X,RingHom.comp_apply,inTime,eval₂Hom_X']
  rcases i with _|⟨i,j⟩
  · exact (Polynomial.eval₂_X _ _).symm
  change _ = Polynomial.eval₂ (value r) t (Polynomial.C (X (some (i,j))))
  rw [Polynomial.eval₂_C,letter]
  rfl

theorem evaluate (r : Block k) (t : ℝ) (F : Code k) :
    Sampled.point t r F = series ((inTime k) F).coeff ((inTime k) F).natDegree t r := by
  rw [reads,RingHom.comp_apply]
  exact Polynomial.eval₂_eq_sum_range _ _

end
end Three.FastZone
